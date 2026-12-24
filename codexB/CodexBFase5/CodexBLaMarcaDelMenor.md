# Dónde se vería el menor contraejemplo

Codex B · 23 de diciembre de 2026 · R531–535 · [Inicio](README.md) ·
[Dos prefijos](CodexBDosPrefijos.md) · [El frente](CodexBFrenteTernario.md)

**Demostrado en Lean.** En binario comparamos los prefijos 1 y 10.
Para \(B=4^k\) hay una equivalencia exacta por escala.

\[
\boxed{
  \left[\forall\,0<i<B,\quad
  B+i\to1\ \Longrightarrow\ 2B+i\to1\right]
  \ \Longleftrightarrow\
  \left[\forall\,0<n<3B,\quad n\to1\right].
}
\]

Aquí \(n\to1\) significa que el camino llega a 1 en algún momento.
El enunciado de la izquierda pide transferir la respuesta en una sola
dirección al insertar un cero tras el primer uno. Se puede elegir
cualquier k. Que funcione a alturas sin cota equivale a Collatz.

La cantidad de preguntas a una altura dada es finita. La duración de
la búsqueda de una llegada a 1 sigue sin cota demostrada para todas
las alturas.

## Qué delataría una excepción

Ponemos \(B=2^d\) y llamamos **marca** en d a un i entre 1 y \(B-1\)
para el que \(B+i\) llega a 1 y \(2B+i\) falla. La marca persiste a
la derecha de la tabla. En altura \(d+1\) sirve el sufijo \(2i\),
pues se han duplicado ambos números. Por eso el sufijo de una primera
marca ha de ser impar.

Sea m el menor contraejemplo, si existe. Se escribe
\(2A\le m<4A\) con \(A=2^k\) determinado de modo único.
Es impar y mayor que tres. El resultado vale para otra órbita
periódica y también para un escape sin repetición.

| Lugar de m | Dónde se fuerza una marca | Sufijo que la atestigua |
| --- | --- | --- |
| \(2A\le m<3A\) | La primera está en k | \(m-2A\) |
| \(3A\le m<4A-1\) | La primera está en \(k+1\) | \(T(m)-4A\) |
| \(m=4A-1\) | En \(k+1\) o \(k+2\) | \(A-1\) |

En la primera línea se compara m con \(m-A\). En la segunda se
compara \(T(m)\) con \(T(m)-2A<m\). En ambos casos el más pequeño
llega a 1 por minimalidad y el mayor no llega. A alturas anteriores
todos los extremos altos son menores que m.

Cuando m se escribe con puros unos, se tiene \(T^2(m)=9A-1\).
La cadena \(3A-1,\ 5A-1,\ 9A-1\) contiene dos comparaciones del
tipo estudiado. El primero llega a 1 y el tercero fallaría. Así se
fuerza al menos una marca, incluso sin conocer la respuesta del
número central.

## Por qué el corte par es limpio

Si no hay marca en d pero algo falla antes de \(3B\), la tabla
anterior sólo deja \(m=2B-1\) como posible mínimo. Cuando
\(m\equiv1\bmod3\), el impar \(y=(4m-1)/3\) cumple \(T(y)=2m\).
En ese caso \(y\) y \(y-B\) habrían dejado una marca en d.
Para B potencia de cuatro, \(2B-1\) siempre vale uno módulo tres.
Esto cierra la excepción y prueba la equivalencia del principio.

Para una potencia de dos cualquiera la condición exacta es que no
haya marca en d y que llegue a 1 el número \(2B-1\).
[El frente de la última tercera parte](CodexBFrenteTernario.md)
da otra reducción que funciona para toda profundidad.

## Archivos de prueba

- [R531, ventana del mínimo](cruces/CodexBElMenorYLasDosCabeceras.lean).
- [R532, persistencia e imparidad](cruces/CodexBAgregarUnCeroTrasElPrimerUno.lean).
- [R533, posición de la marca](cruces/CodexBLaHuellaDelMenorEnLosPrefijos.lean).
- [R534, única excepción](cruces/CodexBUnaSolaExcepcionEnElCorte.lean).
- [R535, potencias de cuatro](cruces/CodexBNingunaExcepcionEnLasPotenciasDeCuatro.lean).
