// Codex B. Ganancias tabuladas para las comprobaciones de prefijos.
// Las entradas siguen exactamente el orden del resto físico en [0,3^k).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char** argv){
    assert(argc==3);
    int k=stoi(argv[1]);
    assert(k>=10 && k<=17);
    vector<uint16_t> v(1);
    for(int d=1;d<=k+1;d++){
        int m=v.size();
        vector<uint16_t> u(m*3);
        #pragma omp parallel for num_threads(3)
        for(int z=1;z<3*m;z++)if(z%3){
            uint64_t h=z;
            int a=0;
            for(int j=1;4961*j<7863*d;j++) {
                h*=2;
                if(h%3==1)a=max(a,7863-4961*j+int(v[(h-1)/3%m]));
            }
            assert(a<=d*2902 && a>=v[z%m]);
            u[z]=uint16_t(a);
        }
        if(d>=10) {
            ofstream f(string(argv[2])+"/ganancia"+to_string(d),ios::binary);
            f.write(reinterpret_cast<char*>(u.data()),u.size()*2);
            f.close();
            assert(f);
        }
        v.swap(u);
    }
}
