# Leonas y Vicuñas · Qué queda después de los 373 bits

[Altura inversa](ALTURA.md) · [Pendiente](PENDIENTE.md) · [Pares a la misma fecha](IGUALES.md)

Se usa \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares.
Un mínimo es el menor entero positivo de una clase de órbitas que
se encuentran, con índices libres. Sea \(x>1\) uno de esos mínimos,
\(Z=T^j x,\ w=w_j(x)\) el número de entradas impares **antes** de \(j\).
Escribo \(\rho=4961/7863\), \(P_j=\lfloor \rho j\rfloor\).
Los cuatro controles son los de [F4-156](ALTURA.md), con \(K=10\).
Se mantiene el signo de [F4-57](CEROS.md). En esta nota una prolongación
es una palabra de paridades que satisface esas condiciones necesarias.
La existencia de prolongaciones arbitrariamente largas no prueba que
un entero positivo fijo las siga todas.

## F4-213. Las cuatro pruebas se mantienen sin fecha máxima

Sean \(V\) una de las cuatro expresiones de la tabla,
\(y>0,\ T^l y=V,\ p=w_l(y),\ l\le17\). Las tres últimas filas
requieren \(Z\) impar. La salida 00 o 01 empieza en el primer par
posterior a la racha impar de \(Z\).

\(V\) | \(e\) | \(g\) | Condición para el encuentro
---|---:|---:|---
\(Z\) | 0 | 0 | Siempre
\(3Z+1\) | 0 | 1 | Siempre que \(Z\) sea impar
\((Z-1)/2\) | 1 | 0 | Salida 00
\(3Z+2\) | 0 | 1 | Salida 01

Si se cumple la condición y \(j\ge19\), se tiene
\[
                 p+P_{j+e-l}+1\ \le\ w+g.                    \tag{1}
\]
En efecto, las identidades de [F4-138](SALTO.md) y \(T(3Z+1)=TZ\)
en el caso impar dan \(x\le y\). Por [F4-160](PENDIENTE.md),
con \(B=201326592\), y la cota previa \(Z\ge x\ge75497472\),
\[
 3^p x\le 2^l V,\qquad 2^e V B^2\le3^g Z(B+1)^2,\qquad
 2^j B^j Z\le3^w(B+1)^j x.
\]
Multiplicar y cancelar da
\(3^p 2^{j+e-l}B^{j+2}\le3^{w+g}(B+1)^{j+2}\).
Como \(0<j+e-l,\ j+2\le18(j+e-l)\), la misma comparación
entera de F4-160 da (1). En \(16\le j\le18\) se conserva la
prueba de potencias separadas de F4-156. Se usa la mejor ganancia
\(3^p/2^l\) con \(p\le10\) en las filas 1 y 3, \(p\le11\) en
las otras. La identidad es admisible, de modo que basta \(l\le17\).

**Conflicto.** Si el signo está pendiente en un sitio de resto 2
módulo 3, los unos conservan ese resto. Al primer cero sigue un sitio
de resto 1 y tiene que ser impar. Está forzada la salida 01. En un
entero positivo siempre existe el primer cero, pues la racha de unos
mide \(v_2(Z+1)\). Se descarta en particular el estado con petición
pendiente, resto 2 y prohibición de 01, aun sin ver el fin de la racha.

[PrecioDeSalida](lean/PrecioDeSalida.lean) y
[CuatroSalidas](lean/CuatroSalidas.lean) formalizan (1).
[SeguirAltura](lean/SeguirAltura.lean) formaliza el conflicto y
los márgenes que siguen. No se necesita un supuesto externo de ciclos.

## F4-214. Tres bits de consulta bastan en la frontera

Una ficha a fecha \(j\) es \((w,z,f)\), con \(z=Z\bmod 3^{10}\)
no múltiplo de tres, \(f=2m+p_0\). El bit \(p_0\) indica petición de
signo pendiente. El modo \(m\) de [F4-157](ALTURA.md) vale 0 si no
hay prohibición, 1 o 2 si se impide 00 o 01 al terminar la racha,
3 o 4 si se impide el bit inmediato 0 o 1. Los bits se leen desde el
sitio \(j\), sin incluirlo en \(w\). Se exige \(w>P_j\).

A fecha 389 se han comparado los siguientes dos criterios.

* **Necesario.** Existe alguna palabra de tres bits que pasa las
  transiciones de 389 a 392. Se aplica el control directo de altura
  y el conflicto anterior hasta 392 inclusive. Se admiten avisos al final.
* **Suficiente para prolongar el filtro.** Existe un camino de
  transiciones aceptadas hasta una fecha \(j\le429\) con
  \(f=0,\ w\ge P_j+14\). Desde ahí se admite por ejemplo
  \(110\,110\,110\ldots\). En general, cualquier cola con al menos
  \(\rho n\) unos en cada prefijo de longitud \(n\) conserva el
  margen de 14. Con 13 ya son inactivos el signo y los cuatro
  controles, incluso los de \(j+1\). Ningún aviso nuevo se produce.

Se probaron \(13\cdot39366\cdot10=5117580\) fichas, incluidos
estados que quizás nunca se visiten, para \(246\le w\le258\).
[Por indicador](evidencia/salidasAltura.csv), los **dos criterios
coinciden en cada ficha**, con 4 411 356 admisibles y 706 224
cerradas. Es una comprobación finita por dos programas. Para
\(w\ge258\) el primer criterio es constante en el peso, pues
\(P_{393}+10=257\) y los umbrales con \(p=11\) se comparan con
\(w+1\). El camino que despeja una ficha con peso 258 sirve
también con pesos superiores. En él no aparece ningún aviso nuevo
al aumentar el peso y los existentes caducan con los mismos bits
o antes. Para el retroceso binario hasta 389 basta saturar en 258.

El [primer programa](control/cierreAltura.cpp) explora por separado
ambas pruebas. El [segundo](control/cotejarCierre.cpp) ensaya las
ocho palabras iniciales y una regla de prolongación explícita. Si no
se hubiera encontrado un testigo para un estado admitido en la prueba
corta, el cotejo habría fallado. Las tres consultas **no** añaden
tres bits a la unidad de medida. Para cubrir una casilla se exige
que fallen todas sus prolongaciones.

## F4-215. Tamaño de la ambigüedad

Tras leer los 389 bits de una casilla que supera F4-214, sea \(A_n\)
el número de sus palabras adicionales de \(n\) bits que aún admiten
prolongación indefinida bajo estos controles. Se pueden exigir
infinitos ceros. Entonces
\[
  A_n\asymp \frac{2^{H_2(\rho)n}}{(1+n)^{3/2}},\qquad
  H_2(p)=-p\log_2p-(1-p)\log_2(1-p).                            \tag{2}
\]
Las constantes pueden tomarse uniformes sobre el conjunto finito de
casillas. Aquí \(H_2(\rho)\) es aproximadamente 0,94995559.

**Por abajo.** Seguir un prefijo fijo de \(d\le40\) pasos que
despeje los avisos. Para \(N=n-d>0\) tomar palabras con
\(\lceil\rho N\rceil\) unos. En cada clase de rotaciones hay una
versión con sumas parciales de bit menos \(\rho\) no negativas,
empezando después de un mínimo. Se obtienen al menos
\(\binom{N}{\lceil\rho N\rceil}/N\) palabras diferentes y se
pueden continuar por bloques 110. Stirling da la cota inferior.

**Por arriba.** Para los bits adicionales poner
\(S_i=\#\{\text{unos hasta }i\}-\rho i\) y \(D=w_{389}-389\rho\).
Se exige \(S_i>-D\). Con bits independientes de probabilidad
\(\rho\) de uno, agrupar por \(S_n\in[-D+m,-D+m+1)\), \(m\ge0\)
entero. En el primer tercio rige la barrera \(-D\) y en el último
leído al revés se exige \(S_{n-i}-S_n>-m-1\). Por (3) de
[Regresos](REGRESOS.md) con barrera constante, las probabilidades
son \(O((1+D)/\sqrt n)\) y \(O((2+m)/\sqrt n)\). Fijados esos
bloques, queda a lo sumo un peso para el centro, con probabilidad
\(O(1/\sqrt n)\) por Stirling. Cada palabra tiene probabilidad
\(2^{-H_2(\rho)n}(\rho/(1-\rho))^{S_n}\).
Al contar palabras se suma una serie geométrica ponderada por
\(2+m\), ya que \(\rho>1/2\). Esto prueba (2).

**En los parámetros 2-ádicos.** Dentro de cada padre, un bit más
del parámetro equivale a un bit más de trayectoria, con los dos hijos
en algún orden, por [alzar](../zorro20261213/Reinicios.lean).
Los cilindros tienen por tanto la misma métrica salvo escala fija.
Las ramas del filtro en cada casilla abierta tienen dimensión de
Hausdorff \(H_2(\rho)\) y medida nula en esa dimensión. La cota
superior y la nulidad se obtienen cubriendo por los \(A_n\)
cilindros. Para la inferior concatenar libremente los bloques buenos
de un tamaño fijo \(N\) grande. Con \(b_N\) opciones, la medida
uniforme de un cilindro de longitud \(n\) tras el prefijo es a lo
sumo \(b_N^{-\lfloor n/N\rfloor}\), de donde la dimensión es al
menos \((\log_2 b_N)/N\). Hacer crecer \(N\).

Cada palabra finita ocurre para infinitos parámetros positivos del
padre. La construcción infinita conserva todos los bits bajos y
produce un parámetro 2-ádico. Para obtener un natural, sus bits de
**parámetro** tendrían que ser finalmente cero. La prueba no impone
esa condición. La dimensión calculada corresponde al filtro y no
atribuye existencia ni dimensión a los contraejemplos de Collatz.

La [nota sobre patrones y mínimos](../../papers/fase4_20261220/PATRONES.md)
recoge las preguntas abiertas sobre la repetición de subárboles y el
papel del bit que conserva al representante.
