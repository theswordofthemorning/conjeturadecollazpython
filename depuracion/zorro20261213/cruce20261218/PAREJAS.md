# La última pareja y los dos sentidos del conteo

[Salón](SALON.md) · [Ternas](TERNAS.md) · [Dos relojes](LIBRES.md)

## Qué mide la espera

Usamos el lector común de Banthia. Una partícula \(p=(a,b)\) significa
\(3^a u+b\). Al consumir el bit bajo \(e\) del parámetro \(u=2v+e\)
se transforma en

\[
 (a+(3^a e+b)\bmod2,\ T(3^a e+b)),
 \qquad T(y)=\begin{cases} y/2 &y\text{ par},\\ (3y+1)/2 &y\text{ impar}.\end{cases}
\]

Todas las partículas leen **el mismo bit**. Después de \(k\) pasos
el estado \((A,B)\) indica que el valor es \(3^A v+B\) para cada
parámetro de la forma \(u=r+2^k v\), con \(0\le r<2^k\).
El exponente A incluye el exponente inicial y los impares leídos.
Si dos estados coinciden, coinciden para todos los \(v\) y siguen juntos.
La primera coincidencia de estados puede diferir de la primera uve
entre dos valores concretos. Llegar al 1 tiene su propio reloj.

Sea \(S_k(p,q)\) la fracción de los \(2^k\) restos \(r\) en que
los dos estados son todavía distintos. Es una ley uniforme sobre
palabras binarias. Una sola palabra de 100 pasos, por ejemplo, sirve
para infinitos parámetros de tamaños diferentes.

## Media infinita y separación con desnivel

Para \(p\ne q\), con \(g=|p_1-q_1|\) la diferencia de exponentes y
\(G=\max(1,g)\), se prueba

\[
 S_k(p,q)\ge \frac{G}{\sqrt{G^2+3k}}.
\]

Cuando el desnivel es positivo, los dos hijos conservan el desnivel
o lo cambian en una unidad en direcciones opuestas. La función
\(3(M^2-k)g-g^3\) está por debajo del promedio de las continuaciones
con \(k-1\) pasos restantes. En el extremo vale como máximo \(2M^3\).
Tomar \(M^2=g^2+3k\). En empate de exponentes con partículas distintas
éstas siguen distintas al menos un paso. El argumento se adapta a
no tocar una barrera B partiendo **por encima** de ella, usando \(g-B\).

En particular \(\sum_{j<n^2} S_j\ge n/2\). La cota superior
`Fuse.Couple.fair_tail` de Banthia en los cuadrados y la monotonía
dan \(S_k=O_{p,q}(1/\sqrt{k})\). Así, en el modelo de palabras comunes,
la probabilidad de no coincidir jamás es cero y la media de espera es
infinita. Un conjunto nulo puede contener parámetros enteros concretos.
La cota de abajo sola tampoco dice qué proporción real sobrevive a
una fecha determinada.

- [Cubica](lean/Cubica.lean), [SeparacionSostenida](lean/SeparacionSostenida.lean),
  [ColaPareja](lean/ColaPareja.lean) y [ColaConPatron](lean/ColaConPatron.lean).
- Para \(w\) impar positivo, \(c\ge0\), al leer \(c+wx\) en el plazo
  \(k=\lfloor\log_2 x\rfloor\), la serie de \(1/x\) sobre los
  supervivientes diverge. Cada intervalo \([2^k,2^{k+1})\) permuta
  los residuos y aporta al menos \(S_k/2\). Véase también
  [LecturaImpar](lean/LecturaImpar.lean).

## Poco tiempo en cualquier banda fija

El precio anterior abarca **todos** los desniveles. Para el tiempo de
ocupación del nivel \(i\), poner \(f_i=4+v_2(i)\) si \(i>0\),
\(r_i=2(f_i+1)\) y \(r_0=1\). En nivel positivo se usa

\[
 r_i(g-i)_+ + {\bf1}_{g=i}(f_i-H),
\]

donde H es el crédito de paridad común `Fuse.Couple.clock`.
En media crece al menos una unidad cuando la pareja sigue viva en
el nivel \(i\). Se resta esta función, multiplicada por una cota del
horizonte y el desnivel, del presupuesto para la pareja de Banthia
multiplicado por \(r_i\). En el nivel cero se refuerza directamente el
coste del empate. Para \(p=(a,b),q=(c,e)\) se obtiene

\[
 \sum_{j<n}\Pr(\text{estados distintos a }j,\ g_j=i)
 \le r_i\,2^{5200}(1+g+\sqrt b+\sqrt e),\qquad
 \sum_{i=0}^B r_i\le1+12B.
\]

Para \(x,x+1\), en la fecha binaria de \(x\), la suma de \(1/x\)
con valores diferentes y desnivel \(\le B\) está acotada por
\((1+12B)2^{5201}\). Por tanto la divergencia de la pareja persiste
al exigir desnivel mayor que cualquier B fijo. En los vecinos a esa
fecha el mayor peso da un valor estrictamente mayor que \(3^B\) veces
el otro. El \(+1\) de las iteraciones se controla en la prueba.

- [Ocupacion](lean/Ocupacion.lean), [Empates](lean/Empates.lean),
  [TiempoLocal](lean/TiempoLocal.lean), [ParejaFisica](lean/ParejaFisica.lean),
  [BandaParejas](lean/BandaParejas.lean) y [Distancia](lean/Distancia.lean).

## Fila de Victus y vecinos del laboratorio

Para \(q=24t+19\) se obtiene \(x=4q-2=10+2^5(2+3t)\).
Tras los cinco bits iniciales los vecinos dejan \((1,1),(3,10)\).
El nuevo coeficiente 3 es impar. El ajuste del reloj y el control de
[rapidez](lean/Rapidos.lean) dan divergencia de \(\sum1/q\) con
ambas ramas rápidas y lejos en la fecha binaria. Véanse
[SeparaFila](lean/SeparaFila.lean) y [FilaBanda](lean/FilaBanda.lean).
Al añadir el verdadero desacuerdo sobre el mínimo de clase queda el
criterio de retiro. La finitud de la serie con ese último filtro sigue
abierta. Para las progresiones literales de los 6.800 padres se da la
versión en [Salón](SALON.md).

## Control

[Partículas](control/particulas.py) comprueba la pendiente con dos
elevaciones de cada palabra e itera la ley de los hijos por separado.
Ensaya la cota cúbica en 15 parejas sobre todos los períodos hasta
15 bits. En el último, los estados de \(u,u+1\) siguen distintos en
20.318 de 32.768 residuos. La columna `par01` cuenta esos casos.
[Tabla](evidencia/particulas1.txt) · [Comandos](TERNAS.md).
