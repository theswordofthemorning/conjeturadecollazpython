"""Genera las máscaras finitas, compila sus pruebas y las reproduce.

Las máscaras y los términos calculados son transitorios. El enunciado
que se exporta al final no menciona ninguna tabla.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import FASE, BASE, compilar, ejecutar

NIVELES = range(-6, 7)
BIBLIOTECA = [FASE/'lean'/(f+'.lean') for f in [
    'MascaraSaltos', 'HormigasPaso', 'HormigasCota', 'HormigasLectura', 'HormigasRemate',
    'HormigasTorre', 'HormigasCasilla']]
OPCIONES = 'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'


def mascara(b):
    # Un byte 0 o 1 por estado. La posición de menor índice va en el bit bajo.
    return sum(int.from_bytes(b[i::8], 'little') << i for i in range(8))


def bloque(n):
    # Las cadenas hexadecimales largas se parten para agilizar el análisis.
    def unir(s):
        if len(s) <= 1024:
            return '0x'+s
        m = len(s)//2
        return '(('+unir(s[:m])+f' <<< {4*(len(s)-m)}) ||| '+unir(s[m:])+')'
    return unir(f'{n:x}')


def tachar(k, d, i):
    # A diferencia de la tabla en valor absoluto se conserva el signo
    # del desfase, incluso en los cruces de nivel cero.
    a = 2**22
    if k >= 0:
        x = a+i
        y = 3**k*x+d
    else:
        y = a+(i+d) % 2
        x = 3**(-k)*y-d
    assert x % 2 == i and min(x, y) > 0
    h = k+y % 2-x % 2
    v = x//2+(x % 2)*(x+1)
    w = y//2+(y % 2)*(y+1)
    return h, 3**max(-h, 0)*w-3**max(h, 0)*v


def cierres():
    R = 2**18
    activa = {g: bytes(2*R) for g in NIVELES}
    activa[0] = bytes(R)+bytes([1])+bytes(R-1)
    salida = {g: [mascara(activa[g])] for g in NIVELES}
    indices = {}
    for g in NIVELES:
        for r in range(2):
            indices[g, r] = []
            for i in range(2):
                h, c = tachar(g, r-R, i)
                if h in NIVELES:
                    a = tachar(g, r-R+2, i)[1]-c
                    assert a in (1, 3)
                    indices[g, r].append((h, 3*R+c, a))
    for _ in range(23):
        rellena = {g: bytes(2*R)+b+bytes(2*R) for g, b in activa.items()}
        for g in NIVELES:
            bits = bytearray(2*R)
            for r in range(2):
                unidos = 0
                for h, j, a in indices[g, r]:
                    candidatos = rellena[h][j:j+a*R:a]
                    assert len(candidatos) == R
                    unidos |= int.from_bytes(candidatos, 'little')
                bits[r::2] = unidos.to_bytes(R, 'little')
            activa[g] = bits
            salida[g].append(mascara(bits))
    return salida


def guardar_tablas(destino, ruta):
    certifica = ruta.read_bytes()
    m = 2**17
    assert len(certifica) == 7*m
    assert certifica[1:m] == certifica[m-1:0:-1]
    finales = cierres()
    for g in NIVELES:
        k = abs(g)
        fila = certifica[k*m:(k+1)*m]
        if g < 0:
            fila = fila[:1]+fila[:0:-1]
        potencial = [mascara(fila.translate(bytes(int(x <= t) for x in range(256))))
                     for t in range(25)]
        nombre = f'CifrasHormigas{g+6:02}'
        ruta = destino/(nombre+'.lean')
        with ruta.open('w', encoding='utf-8') as f:
            print(OPCIONES, file=f)
            print('namespace', nombre, file=f)
            for clave, lista in (('presupuesto', potencial), ('termina', finales[g])):
                print(f'def {clave} (n : Nat) : Nat :=', file=f)
                for n, valor in enumerate(lista):
                    print(f'  if n=={n} then {bloque(valor)} else', file=f)
                print('  0', file=f)
            print('end', nombre, file=f)
        yield ruta


def reunir(destino):
    ruta = destino/'ValoresHormigas.lean'
    with ruta.open('w', encoding='utf-8') as f:
        print('import HormigasRemate', file=f)
        for g in NIVELES:
            print(f'import CifrasHormigas{g+6:02}', file=f)
        print(OPCIONES, file=f)
        print('namespace CertificadoHormigas\nopen HormigasLectura HormigasRemate', file=f)
        for clave in ('presupuesto', 'termina'):
            print(f'def {clave} (g : Int) (n : Nat) : Nat :=', file=f)
            for g in NIVELES:
                print(f'  if g==({g}) then CifrasHormigas{g+6:02}.{clave} n else', file=f)
            print('  0', file=f)
        print('''def Listo (g : Int) : Prop :=
  (∀ t<25, ∀ r<2, prueba presupuesto g t r = true) ∧ previo termina g ∧
  cubierto (termina g 23) (123000/3^((6-g.natAbs)/2)) = true
end CertificadoHormigas''', file=f)
    return ruta


def fila(destino, g):
    ruta = destino/f'VerHormigas{g+6:02}.lean'
    ruta.write_text(f'''import ValoresHormigas
{OPCIONES}
namespace CertificadoHormigas
theorem lista{g+6:02} : Listo ({g}) := by
  unfold Listo
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · unfold HormigasRemate.previo
    decide +kernel
  · decide +kernel
#print axioms lista{g+6:02}
end CertificadoHormigas
''', encoding='utf-8')
    return ruta


def cierre(destino):
    ruta = destino/'TodasHormigas.lean'
    with ruta.open('w', encoding='utf-8') as f:
        for g in NIVELES:
            print(f'import VerHormigas{g+6:02}', file=f)
        print('import HormigasCasilla', file=f)
        print(OPCIONES, file=f)
        print('''namespace CertificadoHormigas
open HormigasCota HormigasLectura HormigasRemate HormigasPaso
theorem niveles (g : Int) (h : g.natAbs≤6) : Listo g := by''', file=f)
        print('  have e : '+' ∨ '.join(f'g=({g})' for g in NIVELES)+' := by omega', file=f)
        print('  rcases e with '+'|'.join('rfl' for g in NIVELES), file=f)
        for g in NIVELES:
            print(f'  · exact lista{g+6:02}', file=f)
        print('''theorem disponible : Certifica presupuesto := by
  exact ⟨by decide +kernel,fun g h => (niveles g h).1⟩
theorem termina_bien : Ultimo termina := fun g h => (niveles g h).2.1
theorem acotado : Remate := basta termina_bien (fun g h => (niveles g h).2.2)
theorem breve : Cortos := pocos termina_bien (by decide +kernel)
theorem universal (n : Nat) (d : Int) (h : 3^n*d.natAbs^5 ≤ 32^n) : Fuerza (n+10) 0 d :=
  logaritmo (potencial disponible) acotado breve n d h

theorem distancia (n x y a : Nat) (ha : a%2=1)
    (h : 3^n*((y:Int)-x).natAbs^5 ≤ 32^n) :
    ∃ r < 2^(n+10), ∀ q, let s:=a*(r+2^(n+10)*q)
      Salidas.iterar (n+10) (x+s) = Salidas.iterar (n+10) (y+s) ∧
      Reinicios.peso (n+10) (x+s) = Reinicios.peso (n+10) (y+s) := by
  have p : ∀ t, rel 0 ((y:Int)-x) (x+a*t) (y+a*t) := by
    intro t
    simp [rel,P]
    omega
  obtain ⟨r,hr,hq⟩:=realiza (universal n _ h) ha ha p
  exact ⟨r,hr,fun q => ⟨(hq q).1, by have := (hq q).2; omega⟩⟩
open HormigasCasilla
theorem tras_bits (j x y a n f : Nat) (ha : a%2=1)
    (hf : max (Reinicios.peso j x) (Reinicios.peso j y)+
      ((Reinicios.peso j y:Int)-Reinicios.peso j x).natAbs ≤ f)
    (p : 3^n*(3^f*(((y:Int)-x).natAbs+1))^5 ≤ 32^n*(2^f)^5) :
    ∃ l ≤ HormigasTorre.coste ((Reinicios.peso j y:Int)-Reinicios.peso j x).natAbs+n+10,
      Encuentro j x y a l :=
  casilla universal j x y a n f ha hf p
theorem corte389 (x a : Nat) (ha : a%2=1) :
    ∃ l ≤ 2035, Encuentro 389 (x+1) x a l := todos universal x a ha
theorem dificil (t a : Nat) (ha : a%2=1) :
    let x:=65534+65536*t
    ∃ l ≤ 1968, Encuentro 389 (x+1) x a l := cabecera universal t a ha
#print axioms universal
#print axioms distancia
#print axioms tras_bits
#print axioms corte389
#print axioms dificil
end CertificadoHormigas''', file=f)
    return ruta


def preparar(args):
    destino = args.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))

    def verificar(ruta):
        return compilar(ruta, destino, entorno)

    print(ejecutar(['lean', '--version'], destino, entorno).strip())
    for fuente in [*BASE[:2], *BIBLIOTECA]:
        print(verificar(fuente), flush=True)
    with ThreadPoolExecutor(max_workers=args.trabajos) as cola:
        for informe in cola.map(verificar, guardar_tablas(destino, args.quinto)):
            print(informe, flush=True)
        print(verificar(reunir(destino)), flush=True)
        for informe in cola.map(verificar, (fila(destino, g) for g in NIVELES)):
            print(informe, flush=True)
    print(verificar(cierre(destino)), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--quinto', type=Path, required=True)
    p.add_argument('--trabajos', type=int, required=True)
    preparar(p.parse_args())
