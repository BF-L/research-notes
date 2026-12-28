"""Check an explicit six-chromatic rectangle family. Python 3.10+."""
import csv
from itertools import product, combinations
from pathlib import Path

def require(ok, why):
    if not ok:
        raise ValueError(why)

ports = ("ABCKT", "BCEFGLT", "CFGHIT", "GIJT")
vertices = sorted(set("".join(ports)))
links = "AE AF EH HJ JF BI BH CJ IL LK KG".split()
nodes = ["".join(s) for depth in range(5)
         for s in product("1234", repeat=depth)]

# Every port includes T. Renaming its color to 0 leaves four possible
# auxiliary colors per port. Enumerate every two-color choice at every vertex.
def check_palettes():
    pairs = [(vertices.index(a), vertices.index(b)) for a,b in links]
    for aux in product(range(1,5), repeat=4):
        choices = []
        for v in vertices:
            seen = {aux[i] for i, port in enumerate(ports) if v in port}
            choices.append([0] if len(seen)>1 or v=="T" else [0, seen.pop()])
        for word in product(*choices):
            require(any(word[i]==word[j] for i,j in pairs), "palette escape")
    print("Two-color port palettes excluded: 256 / 256")

def check():
    with Path(__file__).with_name("boxes.csv").open(encoding="ascii", newline="") as src:
        records = list(csv.DictReader(src))
    boxes, colors, owner = [], [], {}
    for i,row in enumerate(records):
        l,r,b,t,c = (int(row[k]) for k in ("left","right","bottom","top","color"))
        require(l<r and b<t and 1<=c<=6, "invalid box or color")
        boxes.append((l,r,b,t))
        colors.append(c)
        for token in row["roles"].split():
            require(token not in owner, "duplicate role")
            owner[token] = i
    require(len(boxes)==len(set(boxes))==3598, "distinct boxes")
    require(set(owner)=={s+v for s in nodes for v in vertices}, "role set")
    graph = [set() for _ in boxes]
    pairs = edges = 0
    for i,(l,r,b,t) in enumerate(boxes):
        for j in range(i):
            pairs += 1
            x,X,y,Y = boxes[j]
            if X<l or r<x or Y<b or t<y:
                continue
            require(colors[i]!=colors[j], "color conflict")
            require(graph[i].isdisjoint(graph[j]), "triangle")
            graph[i].add(j)
            graph[j].add(i)
            edges += 1
    print(f"Boxes: {len(boxes)} | pairs: {pairs} | edges: {edges}")
    print("Triangles: 0 | proper coloring: 6 colors")
    require(edges==32615, "edge count")
    for s in nodes:
        require(len({owner[s+v] for v in vertices})==12, "collapsed copy")
        for a,b in combinations(vertices,2):
            expected = (a+b in links or b+a in links)
            require((owner[s+a] in graph[owner[s+b]])==expected, "local mismatch")
    count = 0
    for path in (s for s in nodes if len(s)==4):
        for level,digit in enumerate(path):
            for h,v in product(ports[int(digit)-1], ports[level]):
                i,j = owner[path[:level]+h], owner[path+v]
                require(i in graph[j], "missing crossing")
                l,r,b,t = boxes[i]
                x,X,y,Y = boxes[j]
                require(l<x<X<r and y<b<t<Y, "non-strict crossing")
                count += 1
    require(count==30976, "crossing count")
    print(f"Induced copies: {len(nodes)} | required crossings with multiplicity: {count}")
    check_palettes()
    print("PASS")

if __name__ == "__main__":
    check()
