# Six colors from 3,598 rectangles · 3,598 个矩形的六着色证书

Each row is a closed rectangle. Two rectangles are neighbors when they meet. The graph has no triangles but needs exactly six colors. Run the offline check from this folder with Python 3.10+ and the standard library.

每行是一个闭矩形，相交即相邻。这个图没有三角形，恰需六种颜色。进入本目录，使用 Python 3.10 或更新版本离线运行，无需额外依赖。

    python3 -I check.py

Compare the output with [expected.txt](expected.txt). [boxes.csv](boxes.csv) contains integer endpoints, a coloring and a map to local copies. [NOTE.md](NOTE.md) explains why five colors fail and credits the earlier construction.

输出应与 [expected.txt](expected.txt) 一致。[boxes.csv](boxes.csv) 给出整数端点、颜色和局部副本对应关系。[说明](NOTE.md) 解释五色为何不足，并列出原始出处。

AI-assisted work, without peer review or a guarantee of originality. No claim of global minimality, a size record or priority for a local optimum.

本例由 AI 辅助整理，未经同行评审，原创性未获保证。不主张全局最小、规模纪录或局部最优的优先权。

## Licensing · 许可

LBF serves only as repository maintainer and licensor. MIT covers the new code in `check.py`. CC BY 4.0 covers the original documentation (`README.md`, `NOTE.md`) and project-generated data (`boxes.csv`, `expected.txt`). Both licenses apply only to rights the licensor can grant. Third-party material and rights are excluded. See [LICENSE.md](LICENSE.md).

LBF 仅为仓库维护者和许可方。`check.py` 中新增的代码采用 MIT 许可。原创文档（`README.md`、`NOTE.md`）及本项目生成的数据（`boxes.csv`、`expected.txt`）采用 CC BY 4.0 许可。两项许可仅限于许可方有权授予的权利，不含第三方内容或权利。详见 [LICENSE.md](LICENSE.md)。
