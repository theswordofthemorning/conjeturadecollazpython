# Un mismo conjunto de techos para todas las fugas posibles

[Inicio](README.md) · [Parejas por franja](CodexBFranjasV.md) · [Los tres recorridos](CodexBTresReglas.md) · [El relevo del 27](CodexBTransicion27.md)

## Qué se mira

Fijemos una clase que escape, si existe. Sea \(m\) su menor entero y
\(v\) el primer entero por precio de la misma clase. La pareja existe y
es única por los resultados de [la regla de centros](CodexBLimite.md).
Dos orígenes están reunidos bajo b cuando sus caminos hasta algún
encuentro caben por completo en \([1,b]\). Los relojes son libres.

Se sigue T desde v hasta el **primer sitio P mayor que b**. Si
\(v\le b\) y la pendiente
\(\lambda_j(v)=3^{w_j(v)}/2^j\) de esa llegada no supera todas las
anteriores, se carga un fallo a la pareja. El peso de una fecha cuenta
los impares anteriores a esa fecha. Es una comparación entre fechas
del mismo entero v. En la [criba de precio](CodexBCribaPrecio.md)
se pregunta por otro suceso, la primera vez que \(\lambda_j(v)v>b\).

## Resultado simultáneo

**Demostrado en Lean.** Sea \(D(b)\) la cantidad de permanentes que
fallan en b, incluidos los que aún no se hayan reunido con el mínimo.
Entonces
\[
 \sum_{b\ge0}\frac{D(b)}{b+1}\le \frac{1856}{9},
 \qquad
 \lim_{N\to\infty}\frac{1}{N}\sum_{b<N}D(b)=0.
\]
El conjunto \(E=\{b:D(b)>0\}\) tiene densidad natural cero.

**Cada b fuera de E funciona a la vez para todas las clases que escapen.**
Para cada pareja \(m,v\), son equivalentes

* los dos recorridos ya se reunieron bajo b,
* los dos salen por el mismo P y la V clásica de valor \(2P\) cumple
  las condiciones que siguen.

Se tiene \(2b<2P\le3b+1\). Los dos recorridos pasan por el mismo
predecesor impar de la V, por \(2P\) y por P. En el árbol de primeras
llegadas a P, el menor origen es m y el primero por precio es v.
Al completar desde P la racha impar se alcanza una cima par cuyo
pie aparece en J y L desde m y en L* desde v.

Para un techo cualquiera, incluso dentro de E, la segunda condición
equivale exactamente a que la pareja ya se haya reunido y v no falle.
La prueba está en [MismaSalida](lean/CodexBMismaSalida.lean) y
[MediaDesfase](lean/CodexBMediaDesfase.lean).

Este orden de los cuantificadores es importante. Hay un **solo**
conjunto de excepciones con carga total finita aunque haya infinitas
clases. El comienzo de la reunión depende de la pareja. La cota no
fija una altura a la que todas se hayan reunido. Tampoco da un
algoritmo para reconocer E sin identificar los permanentes.

## La cuenta que permite sumar clases

**Primera parte, válida para cualquier entero positivo x.** Escribamos
\(z_i=T^i x,\ H_n=\max_{i\le n}z_i,\ G_n=\max_{i\le n}\lambda_i(x)\).
Sea \(S_x(H)\) la suma de \(1/(b+1)\) en los techos \(x\le b<H\)
donde hay salida y falta el récord de pendiente. Se prueba para cada n
\[
  S_x(H_n)\ \le\ \log\frac{H_n}{xG_n}
       \ \le\ \log\frac{z_n}{x\lambda_n}
       \ \le\ \sum_{i<n}\frac{1}{3z_i}.
\]

Para la primera desigualdad, al crecer H hay dos posibilidades.
Si la pendiente también bate récord, ninguno de los techos nuevos
cobra. El cociente \(H/G\) pasa a valer \(z/\lambda\), que es
creciente en sentido amplio. Si la pendiente no bate récord, G queda
quieto y el incremento \(\log(H'/H)\) paga
\(\sum_{b=H}^{H'-1}1/(b+1)\). Al no crecer H tampoco puede crecer G.
La segunda desigualdad se obtiene eligiendo una fecha que da el máximo
físico y usando que \(z_i/\lambda_i\) no decrece. Para la última, los
pasos pares conservan el cociente y los impares lo multiplican por
\(1+1/(3z_i)\). Se aplica \(\log(1+t)\le t\).

[DesfaseV](lean/CodexBDesfaseV.lean) prueba el coste del intervalo.
[LogPrecio](lean/CodexBLogPrecio.lean) contabiliza el término aditivo.
[CostoDesfase](lean/CodexBCostoDesfase.lean) conserva simultáneamente
la cota para cada fecha anterior y para la fecha actual. El programa
de Lean evita elegir un máximo de pendientes.

**Segunda parte, una trayectoria inyectiva por clase.** Se puede
elegir cualquier colección de tales trayectorias, una por clase
distinta. En el conjunto de todos sus sitios los pares origen y fecha
se distinguen después de avanzar cualquier cantidad fija de pasos.
Una colisión entre clases las identificaría. Dentro de una misma
trayectoria contradiría la inyectividad.

En la franja \([32^k,32^{k+1})\), hacer avanzar todos los sitios
\(5(k+1)\) pasos. La cota de imagen de
[CuentaTreinta de F4](../../depuracion/fase4_20261218/lean/CuentaTreinta.lean)
da a lo sumo \(27^{k+1}+29^{k+1}\le2\cdot29^{k+1}\) sitios.
Su contribución a la última suma es a lo sumo
\((58/3)(29/32)^k\). La serie geométrica da \(1856/9\). Si todos los
sitios de la colección son al menos \(32^a\), se puede multiplicar la
cota por \((29/32)^a\). Esta parte usa la regla finita de F4, sin
la estimación asintótica escrita en [Regresos](../../depuracion/fase4_20261218/REGRESOS.md).

Para todos los techos menores que N basta mirar los inicios menores
que N y sus primeras N fechas de avance. En una trayectoria inyectiva
son N+1 sitios diferentes contando el origen. Por eso el máximo es al
menos N. Se suman las cargas de este rectángulo finito, se intercambia
el orden de las dos sumas y se pasa al límite. La media ordinaria
tiende a cero separando un prefijo fijo del resto, de masa armónica
tan pequeña como se quiera. Véanse [CostoConjunto](lean/CodexBCostoConjunto.lean)
y [TechosSimultaneos](lean/CodexBTechosSimultaneos.lean).

**Tercera parte, los nombres.** Al elegir a los permanentes se tiene
exactamente una trayectoria por clase inyectiva. Por debajo del techo,
dos salidas iguales implican reunión porque desde dentro se entra a P
por un solo predecesor. Si m y v ya se reunieron, salen juntos. El
mínimo de la clase conserva la primera posición física. En un récord
de pendiente, el permanente gana la comparación por precio.
La racha impar siguiente conserva los dos récords. Se aplica
[el encuentro en una cima par](lean/CodexBReencuentroV.lean).

## Un fallo real y qué falta

**Demostrado en Lean en [Salida171](lean/CodexBSalida171.lean).**
Desde 171 se alcanza 386 a fecha 2 y 395 a fecha 29. Cada techo de
386 a 394 cobra. El máximo anterior de altura es 386 y
\(3^{19}/2^{29}<9/4\). De 395 a 592 el primer exceso es 593 a
fecha 30 y desaparece el fallo. El 171 ya perdió su precio a más
tardar al llegar a 41 a fecha 10. Por tanto este ejemplo demuestra
que el fenómeno existe en un origen admisible. Queda abierta su
posibilidad en un permanente.

Los dos cálculos cubren niveles distintos. Para los ceros de la
densidad de orígenes se usan los [modelos de vueltas](CodexBTresReglas.md).
Aquí se siguió la salida de un origen fijo mientras se mueve b.
Ninguna de las dos densidades excluye por sí sola un camino infinito.
Si no hubiera fugas, el conjunto E sería vacío por definición.

