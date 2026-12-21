// Codex B. Lectura de las dos codificaciones de la capa de la fecha 49.
#pragma once
#include <cassert>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <fstream>
#include <cstring>

namespace Lecturas16 {
using namespace std;
using u32=uint32_t;
constexpr int M=4782969,A=9*M,N=2*(M/3);
static_assert(sizeof(int)==4&&sizeof(u32)==4);
template<class T> void cargar(ifstream& f,vector<T>& v,size_t n){
    v.resize(n);
    f.read(reinterpret_cast<char*>(v.data()),n*sizeof(T));
    assert(f);
}
struct Normal {
    int l=0;
    vector<int> donde;
    vector<u32> pares;
    vector<uint8_t> e;
    void abrir(ifstream& f,int w){
        int h[5];
        f.read(reinterpret_cast<char*>(h),sizeof(h));
        assert(f&&h[0]==w&&h[1]==6&&h[2]==N&&h[3]==A&&h[4]>=N&&h[4]<=9*N);
        l=2*h[1];
        cargar(f,donde,N+1);
        assert(donde[0]==0&&donde[N]==h[4]);
        for(int i=0;i<N;i++){
            int d=donde[i+1]-donde[i];
            assert(d==1||d==3||d==9);
        }
        cargar(f,e,h[4]);
        cargar(f,pares,size_t(2*l)*h[4]);
    }
    const u32* posicion(int z,int& amb) const {
        const int k=int((uint64_t(1)<<49)%A);
        int q=uint64_t(k)*z%A;
        int r=q%M;
        int i=r-r/3-1;
        int id=donde[i]+(q/M)%(donde[i+1]-donde[i]);
        amb=e[id];
        return pares.data()+2*l*id;
    }
};
struct Fisica {
    int l=0,t=0;
    vector<int> donde;
    vector<u32> normal,mas;
    void abrir(ifstream& f,int w){
        int h[4];
        f.read(reinterpret_cast<char*>(h),sizeof(h));
        assert(f&&h[0]==w&&h[1]==N&&h[2]==(389-w)/32+1&&h[3]>=0&&h[3]<=2*N);
        l=h[2];t=2*l+1;
        cargar(f,donde,N);
        for(int v:donde)assert(v==-1||(v>=0&&v/2+(v%2?8:2)<=h[3]));
        cargar(f,normal,size_t(t)*N);
        cargar(f,mas,size_t(t)*h[3]);
    }
    const u32* posicion(int z,int& amb) const {
        int r=z%M;
        int i=2*(r/3)+r%3-1;
        int off=donde[i];
        int lift=off<0?0:(z/M)%(off&1?9:3);
        const u32* ptr=lift?mas.data()+t*((off>>1)+lift-1):normal.data()+t*i;
        amb=ptr[2*l];
        return ptr;
    }
};
}
