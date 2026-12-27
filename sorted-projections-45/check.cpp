#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

constexpr int MOD = 65521;
constexpr int D[4][3] = {
    {1,1,1},
    {1,7,29},
    {1,83,157},
    {1,373,997}
};

using Perm = vector<int>;
using ll = long long;

int n, N;
vector<Perm> P;
vector<vector<int>> mul;
vector<int> invp, invmod;
vector<int> seq;
int cnt[5][5];
ll hist[8], failures;

int id(const Perm& a) {
    return lower_bound(P.begin(), P.end(), a) - P.begin();
}

void initialize(int size) {
    n = size;
    P.clear();
    Perm a(n);
    iota(a.begin(), a.end(), 0);
    do {
        P.push_back(a);
    } while (next_permutation(a.begin(), a.end()));

    N = P.size();
    invp.resize(N);
    mul.assign(N, vector<int>(N));

    for (int i=0; i<N; ++i) {
        Perm b(n);
        for (int j=0; j<n; ++j)
            b[P[i][j]] = j;
        invp[i] = id(b);

        for (int j=0; j<N; ++j) {
            for (int k=0; k<n; ++k)
                b[k] = P[i][P[j][k]];
            mul[i][j] = id(b);
        }
    }

    invmod.assign(MOD,0);
    invmod[1] = 1;
    for (int i=2; i<MOD; ++i)
        invmod[i] = MOD -
            (ll)(MOD/i)*invmod[MOD%i]%MOD;

    fill(begin(hist),end(hist),0);
    failures = 0;
    for (auto &row : cnt)
        fill(begin(row),end(row),0);

    seq = {0};
    for (int i=0; i<n; ++i)
        cnt[i][i] = 1;
}

bool canonical() {
    int l = seq.size();
    if (l == 1) return true;

    assert(l >= 1 && l <= 7);
    vector<int> b(l);

    for (int i=0; i<l; ++i) {
        if (i && seq[i]==seq[i-1]) continue;

        int a = seq[i];

        for (int h=0; h<N; ++h) {
            int left = mul[h][invp[a]];

            for (int j=0; j<l; ++j)
                b[j] = mul[mul[left][seq[j]]][invp[h]];

            sort(b.begin(),b.end());
            if (lexicographical_compare(
                    b.begin(),b.end(),seq.begin(),seq.end()))
                return false;
        }
    }
    return true;
}

bool fullrank() {
    int M[20][12] = {};
    int rows = 4*n;
    int cols = 3*(n-1);

    for (int j=0; j<4; ++j) {
        for (int i=0; i<n; ++i) {
            int row = j*n+i;

            for (int t=0; t<3; ++t) {
                int x = P[seq[t]][i];
                int y = P[seq[j+3]][i];

                if (x<n-1) M[row][3*x+t] += D[j][t];
                if (y<n-1) M[row][3*y+t] -= D[j][t];
            }
        }
    }

    for (int i=0; i<rows; ++i)
        for (int j=0; j<cols; ++j)
            M[i][j]=(M[i][j]+MOD)%MOD;

    int r=0;
    for (int c=0; c<cols; ++c) {
        int i=r;
        while (i<rows && M[i][c]==0) ++i;
        if (i==rows) return false;

        for (int j=0; j<cols; ++j)
            swap(M[i][j],M[r][j]);

        int scale=invmod[M[r][c]];
        for (int j=c; j<cols; ++j)
            M[r][j]=(ll)M[r][j]*scale%MOD;

        for (int a=r+1; a<rows; ++a) {
            int f=M[a][c];
            if (!f) continue;

            for (int j=c; j<cols; ++j)
                M[a][j]=(M[a][j]+
                    (ll)(MOD-f)*M[r][j])%MOD;
        }
        ++r;
    }
    return r==cols;
}

void dfs(int start, bool use_canonical) {
    if (use_canonical && !canonical()) return;

    int l=seq.size();
    ++hist[l];

    if (l==7) {
        if (!fullrank()) {
            ++failures;
            for (int x:seq) cerr << x << ' ';
            cerr << '\n';
        }
        return;
    }

    for (int a=start; a<N; ++a) {
        bool ok=true;
        for (int i=0; i<n; ++i)
            if (cnt[i][P[a][i]]>=2) {
                ok=false;
                break;
            }

        if (!ok) continue;

        for (int i=0; i<n; ++i)
            ++cnt[i][P[a][i]];

        seq.push_back(a);
        dfs(a,use_canonical);
        seq.pop_back();

        for (int i=0; i<n; ++i)
            --cnt[i][P[a][i]];
    }
}

int main() {
    for (int size : {3,4,5}) {
        initialize(size);
        dfs(0,size==5);

        cout << "n=" << size << '\n';
        for (int l=1; l<=7; ++l)
            cout << l << " " << hist[l] << '\n';
        cout << "failures=" << failures << '\n';

        assert(failures==0);

        if (size==3) assert(hist[7]==0);
        if (size==4) assert(hist[7]==831);
        if (size==5) {
            ll expected[8] =
                {0,1,7,29,406,3205,16066,34835};
            for (int l=1; l<=7; ++l)
                assert(hist[l]==expected[l]);
        }
    }
}
