"""Intercambio de seis pasos entre patrones cruzados y directos de Tritonas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path

from control_peso_potencias import certificado, clase, inversa, literal, origenes


def directas(tope):
    cruces = {}
    observados = set()
    for d, w in origenes(tope):
        for caso in inversa(d, w, tope):
            _, t, r, c, D = caso
            if D > r:
                observados.add((d, caso))
            elif r+2 <= tope and t+6 <= d+1:
                elevado = w, t+6, r+1, 64*c+2*3**r, r+2
                cruces[d, elevado] = caso
    assert observados == cruces.keys()
    return cruces


def levanta(d, caso, elevado):
    w, t, g, c, D = caso
    assert g == D+1
    _, k0 = clase(d, caso)
    G, k = clase(d, elevado)
    assert G == g+2 and k % 3**g == k0
    # En los nueve levantamientos, buscar y≡8 mod 27 por la ecuación afín.
    modulo = 3**(g+3)
    opciones = [j for j in range(k0, modulo//3, 3**g)
                if (pow(2, 2*j-d+t, modulo)-c-8*3**g) % modulo == 0]
    assert opciones == [k]
    fila = certificado(g, k, d, caso)
    _, _, _, _, L, y, _, _ = fila
    b = (3**g*y+c)//2**L
    i, resto = divmod(pow(2, 2*k-d+t-L, modulo)-b, 3**(g+1))
    assert resto == 0 and 0 <= i < 9 and (y+2**L*3*i) % 27 == 8
    # Todo candidato directo tiene ese prefijo, por la congruencia binaria.
    C = elevado[3]+2*3**(g+1)
    assert (-C*pow(3**G, -1, 64)) % 64 == 56
    return fila, i


def tabla(filas):
    texto = ['/- Generado por control_directas_peso.py. Filas cruzadas y cifra de ajuste. -/',
             'import DirectasPeso', 'namespace Tritonas.Pesos', '',
             'def directas : List (Fila × Nat) := [']
    texto.extend(f'  ({literal(f)}, {i}),' for f, i in filas)
    texto[-1] = texto[-1][:-1]+']'
    texto.extend(['', 'set_option maxRecDepth 8000', 'set_option maxHeartbeats 50000000', '',
                  'theorem controlDirectas :',
                  '    directas.all (fun p => validaSeis p.1 p.2) = true := by decide +kernel',
                  '', 'theorem todasDirectas {f : Fila} {i : Nat} (h : (f,i) ∈ directas)',
                  '    (n : Nat) : ∃ z, Directo (f.k+3^(f.g+2)*n) z',
                  '      (6+f.j+2*(3^(f.g+2)*n)) (f.g+2) f.d :=',
                  '  directoSerie (f:=f) (i:=i) (List.all_eq_true.mp controlDirectas _ h) n',
                  '', '#print axioms controlDirectas', '#print axioms todasDirectas',
                  'end Tritonas.Pesos', ''])
    return '\n'.join(texto)


def verificar(tope, salida):
    cruces = directas(tope)
    filas = sorted(levanta(d, caso, e) for (d, e), caso in cruces.items())
    assert len(filas) == 28 and all(f[1] == 34 for f, _ in filas)
    frecuencias = Counter(f[0] for f, _ in filas)
    padres = {k % 3**34 for k in frecuencias}
    assert len(frecuencias) == 27 and len(padres) == 19
    grupos = Counter(k % 3**35 for k in frecuencias)
    assert Counter(grupos.values()) == {1: 23, 2: 2}
    assert min(frecuencias) == 6420593630678144
    print('Peso, patrones directos y clases', tope, len(filas), len(frecuencias))
    print('Por defecto', sorted(Counter(f[2] for f, _ in filas).items()))
    print('Clases por resto módulo 3^35', sorted(Counter(grupos.values()).items()))
    print('Clases de procedencia módulo 3^34', len(padres))
    print('Restos repetidos', sorted(k for k in frecuencias if frecuencias[k] > 1))
    print('Menor k y H', min(frecuencias), 2*min(frecuencias)+1)
    print('Densidad en k', Fraction(len(frecuencias), 3**tope))
    salida.write_bytes(tabla(filas).encode('utf-8'))


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--peso', type=int, required=True, choices=[36])
    opciones.add_argument('--salida', type=Path, required=True)
    args = opciones.parse_args()
    verificar(args.peso, args.salida)
