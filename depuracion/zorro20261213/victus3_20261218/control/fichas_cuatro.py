"""Certificados de las entradas pequeñas y de las siete familias de fórmulas."""
from argparse import ArgumentParser
import csv
from pathlib import Path


def iterar(n, h):
    x = n
    w = 0
    for i in range(h+1):
        yield i,x,w
        w += x%2
        x = (3*x+1)//2 if x%2 else x//2


def chicos():
    visitas = {}
    for n in range(1,6300):
        if n>1:
            pasos = list(iterar(n,62))
            s,m,j = 63,0,0
            for i,x,w in pasos:
                k,a,b = visitas.get(x,(67,0,0))
                if k<=w+2:
                    s,m,j = i,a,b
                    break
            u = s
            if s and 100*(pasos[s-1][2]+1)>n:
                for i,x,w in pasos[:s]:
                    if visitas.get(x,(67,0,0))[0]<=w+4:
                        u = i
                        break
            yield f'⟨{n},{s},{m},{j},{u}⟩'
        vistos = set()
        x = n
        i,w = 0,0
        while x>=n and x not in vistos and w<=66:
            visitas[x] = min(visitas.get(x,(67,0,0)),(w,n,i))
            vistos.add(x)
            i += 1
            w += x%2
            x = (3*x+1)//2 if x%2 else x//2


FIN_CHICOS = """
theorem cubre : lista.map Ficha.n = List.range' 2 6298 := by decide +kernel
theorem por_sitio (n h : Nat) (h62 : h≤62) :
    Llega n h 4 ↔ Llega n h 2 ∨ Sirve n h (llegada n h) := by
  exact equivalencia (fun g no => (todas valida cubre n h h62 g no).1)
theorem por_origen (n h : Nat) (h32 : h≤32) :
    Llega n h 4 ↔ Llega n h 2 ∨ Sirve n h (inicio n) := by
  exact equivalencia (fun g no => (todas valida cubre n h (by omega) g no).2 h32)
end Iniciales
#print axioms Iniciales.cubre
#print axioms Iniciales.por_sitio
#print axioms Iniciales.por_origen
"""

FIN_ALTAS = """
theorem cuenta : lista.length=4811 := by decide +kernel
theorem testigos (f : Ficha) (hf : f∈lista) (v : Nat) : Realiza f v := by
  exact realiza (List.all_eq_true.mp valida f hf) v
end Altas
#print axioms Altas.cuenta
#print axioms Altas.testigos
"""


def altas(ruta):
    with ruta.open() as f:
        filas = csv.reader(f)
        next(filas)
        for fila in filas:
            a,b,r,h,t,e,m = map(int,fila)
            yield f'⟨{a},{b+45},{r},{h},{t},{e},{m}⟩'


def generar(args):
    if args.tipo=='inicios':
        modulo,nombre,tabla,fin = 'InicialCuatro','Iniciales',list(chicos()),FIN_CHICOS
        assert len(tabla)==6298
    else:
        modulo,nombre,tabla,fin = 'AltasCuatro','Altas',list(altas(args.fichas)),FIN_ALTAS
        assert len(tabla)==4811
    args.destino.mkdir(exist_ok=True)
    cabecera = f"""import {modulo}
namespace {nombre}
open {modulo} CuatroImpares RedondeoCuatro
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
"""
    nombres = []
    for i,j in enumerate(range(0,len(tabla),args.bloque)):
        filas = ',\n  '.join(tabla[j:j+args.bloque])
        texto = cabecera+f"""
def l{i} : List Ficha := [
  {filas}]
theorem v{i} : l{i}.all evaluar=true := by decide +kernel
end {nombre}
"""
        nombres.append(f'{nombre}{i}')
        (args.destino/(nombres[-1]+'.lean')).write_text(texto)
    n = len(nombres)
    lista,prueba = f'l{n-1}',f'v{n-1}'
    for i in range(n-2,-1,-1):
        lista = f'l{i} ++ ({lista})'
        prueba = f'combina v{i} ({prueba})'
    imports = '\n'.join(f'import {v}' for v in nombres)
    texto = imports+'\n'+cabecera+f"""
def lista : List Ficha := {lista}
theorem valida : lista.all evaluar=true := by
  unfold lista
  exact {prueba}
"""+fin
    (args.destino/(nombre+'.lean')).write_text(texto)
    (args.destino/'orden.txt').write_text('\n'.join(nombres+[nombre])+'\n')


if __name__=='__main__':
    p = ArgumentParser()
    p.add_argument('--tipo',choices=['inicios','altas'],required=True)
    p.add_argument('--bloque',type=int,choices=range(1,501),required=True)
    p.add_argument('--fichas',type=Path)
    p.add_argument('--destino',type=Path,required=True)
    generar(p.parse_args())
