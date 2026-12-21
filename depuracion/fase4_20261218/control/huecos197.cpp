// Contraste por posiciones de los ceros y congruencias del origen.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Largo=__uint128_t;
using Natural=std::uint64_t;

struct Caso {
    Largo resto, costo;
    int base;
};

Largo tres[52];
vector<int> por_pares[6];
vector<Caso> casos;
vector<Largo> cortos[5];
int datos[65536][7];

Largo dividir(Largo z,Largo modulo,int n) {
    z%=modulo;
    for (int i=0; i<n; i++) z=(z+(z%2)*modulo)/2;
    return z;
}

void generar(int a,int b,int h,int i,int posicion,Largo suma) {
    if (i==b) {
        const int total=a+b, col=b+h;
        for (int m:por_pares[h]) {
            Largo C=tres[a]+suma+(Largo(m-1)<<total);
            // Resto de 2^334 (V+2) / 3^197.
            Largo clave=dividir(C,tres[a],total+h);
            if (col<5) cortos[col].push_back(clave);
            else {
                // 3^49 x + C es 0 en los 16 bits iniciales.
                int r=0;
                for (int j=0; j<16; j++) {
                    if (((C+tres[49]*r)>>j)&1) r+=(1<<j);
                }
                casos.push_back({clave,C,r});
            }
        }
        return;
    }
    for (int j=posicion; j<=a+i; j++) {
        generar(a,b,h,i+1,j+1,suma+(tres[a+i-j]<<j));
    }
}

int main(int argc, char** argv) {
    if (argc!=3) return 2;
    ifstream archivo(argv[1]), padres(argv[2]);
    string linea;
    getline(archivo,linea);
    int e,x;
    char separador;
    while (archivo>>e>>separador>>x) por_pares[e-137].push_back(x);
    tres[0]=1;
    for (int i=1; i<=51; i++) tres[i]=tres[i-1]*3;
    int a[6]={41,43,44,46,48,49};
    for (int col=0; col<=5; ++col) {
        for (int h=0; h<=col; h++) generar(a[col],col-h,h,0,0,0);
        if (col<5) sort(cortos[col].begin(),cortos[col].end());
    }
    sort(casos.begin(),casos.end(),[](auto u,auto v){
        return (u.resto==v.resto ? u.costo<v.costo : u.resto<v.resto);
    });
    for (size_t i=0; i<casos.size(); i++) {
        Caso s=casos[i];
        int j=0;
        for (; j<5; j++) {
            if (binary_search(cortos[j].begin(),cortos[j].end(),s.resto%tres[a[j]])) break;
        }
        bool sigue=i+1<casos.size() && s.resto==casos[i+1].resto;
        if (sigue) assert(s.costo<casos[i+1].costo);
        if (j==5 && !sigue) j++;
        datos[s.base][j]++;
    }
    map<int,int> filas;
    while (padres>>x) {
        int y=x, palabra=0;
        for (int i=0; i<16; i++) {
            palabra+=((y%2)<<i);
            y=(y+(y%2)*(2*y+1))/2;
        }
        filas[palabra*10+x/65536]=x;
        getline(padres,linea);
    }
    assert(filas.size()==6800);
    cout<<"r,375,378,380,383,386,388,lento\n";
    for (auto par:filas) {
        cout<<par.second;
        for (int n:datos[par.second%65536]) cout<<','<<n;
        cout<<'\n';
    }
}
