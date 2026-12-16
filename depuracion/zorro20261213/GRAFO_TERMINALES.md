# Ratón, Leonas, Cigarras y Vicuñas · Una flecha por terminal

16 de diciembre de 2026 · C69, B60 y A59 · [Red de partida](RED_HUELLAS.md) · [Primera salida](SALIDA_TERMINAL.md) · [Control](CONTROL_SUMIDEROS.md) · [Evidencia](evidencia_sumideros.txt)

## La regla

Se trabaja en enteros positivos. T divide por dos al par y aplica (3a+1)/2 al impar, incluso después de 1. Para límites enteros L y H no negativos se toman ambos lados xₗ=9l+2 e yₗ=81l+20 de cada índice 0≤l<L. Un valor está **usado** si se llega a él por cero o más [bajadas P, D, R, V](HUELLAS_PREFIJO.md#cadenas-decrecientes) desde una fecha 0…H de algún lado. No se cuentan las dos salidas finales opcionales. Para los cruces basta comparar [terminales](TERMINALES_HUELLA.md).

Sea S(a) el conjunto de terminales alcanzados por bajadas desde a, incluida la ruta vacía. Fijar cualquier selector e(a)∈S(a). Las bajadas son estrictas, así que siempre hay una elección. Para cada n≥0 poner

    bₙ=16n+11,    cₙ=24n+17,    wₙ=18n+13.

**S(bₙ) contiene un único terminal sₙ. Si cₙ está usado se traza la flecha sₙ → e(wₙ).** Cada terminal distinto de 1 es fuente de una sola flecha posible. El 1 no tiene ninguna.

Dos lados x,y admitidos pertenecen a la misma componente de la red de huellas exactamente cuando e(x),e(y) están conectados por esas flechas, recorridas en cualquiera de los dos sentidos. [ComponenteTerminal.equivalencia](ComponenteTerminal.lean) lo prueba para todo selector fijo. Las fechas de los distintos lados son independientes. Se preservan las componentes, sin promesa sobre distancias mínimas. No se presupone Collatz.

La [fecha propia](RELOJ_FUENTE.md) de una fuente permite decidir en qué alturas se activan [todas las representadas a seis quintos](PLAZO_FUENTE.md).

## Por qué hay una sola fuente

Si a+1=2ʳv con v impar, definir F(a)=3ʳv. En bₙ se cumple F(bₙ)=36n+27 y bₙ≡3 módulo 4. Sólo queda R mientras se pueda aplicar. Si R lleva de a a d, entonces 2(a+1)=3(d+1) y F(d)=F(a). En la rama de bₙ se conserva además el residuo 3 módulo 4.

Un terminal s>1 es 3 o 7 módulo 12, con F(s)≡3 módulo 4. Su exponente r es al menos dos y 3 no divide v, puesto que 3 no divide s+1. Así F(s) es 27 módulo 36. El exponente de 3 en F(s) recupera r y después v. Esto da ambas direcciones de la biyección

    sₙ ↔ n,    F(sₙ)=36n+27,    cₙ=2F(sₙ)/3−1.

La prueba formal está en [FuenteTerminal](FuenteTerminal.lean). Por ejemplo, n=0 da s₀=7, b₀=11, c₀=17 y w₀=13. Desde 17 se baja por R a 11 y por D a 13. Como S(13)={1}, esta flecha, cuando existe, va de 7 a 1.

## Las bifurcaciones

Considerar dos bajadas desde un mismo valor a. Salvo el par R,D en a=cₙ, los dos hijos alcanzan por bajadas un punto común. Éstas son todas las posibilidades con hijos diferentes.

| Bajadas | Cálculo del punto común |
|---|---|
| P,R | Desde el hijo de R se llega a a/2 por D o por identidad si el hijo es 1. |
| D,V | Se tiene a=8j+5. Desde 6j+4 se pasa por 3j+2 hasta 2j+1 y desde 4j+2 se llega por P a 2j+1. |
| R,V | Si el hijo de R es b, se llega a ⌊b/2⌋ por V desde b y por R desde el otro hijo. |
| R,D con a=24j+5 | Desde 16j+3 se pasa por 8j+1 hasta 6j+1. Desde 18j+4 se pasa por 9j+2 hasta 6j+1. Para j=0 se usa la identidad en 1. |

En a=cₙ los hijos son bₙ y wₙ. Una sola flecha une sus dos conjuntos de hojas porque, por inducción en el valor, cada conjunto ya es conexo. En las otras bifurcaciones, un terminal del punto común hace el mismo trabajo. [BifurcacionTerminal.dos](BifurcacionTerminal.lean) y [ComponenteTerminal.ramas](ComponenteTerminal.lean) verifican estos argumentos. No se necesita afirmar que las dos ramas excepcionales sean siempre disjuntas.

Los conjuntos S(a) y S(T(a)) se tocan en cada paso ordinario. Si a es par se baja de a a T(a) por P. Si es impar se baja de T(a) a a por R. Así todos los terminales de cada lado están conectados. Recíprocamente, una flecha usada procede de un lado cuyas bajadas alcanzan cₙ y por tanto ambas puntas. El selector sólo elige dónde dibujar el enlace.

## Unicidad del sumidero

Llamamos sumidero a un terminal que no tiene flecha saliente en la red considerada. Dado un sumidero r, la propiedad de llegar a r siguiendo flechas hacia delante es constante a través de cada flecha, pues su origen no tiene otro sucesor. Por la equivalencia anterior se conserva en toda la componente. Si r está en ella, todos sus terminales llegan a r. En particular **no puede haber dos sumideros distintos en una componente**. [SumideroTerminal](SumideroTerminal.lean) no requiere que la órbita por T llegue a 1.

Al ser finita la red de etiquetas usadas, la única otra posibilidad es un ciclo dirigido. La [cuenta de pasos pares](SALIDA_TERMINAL.md#pasos-pares) lo descarta cuando algún lado de la componente llega a 1. En las [ocho redes medidas](CONTROL_SUMIDEROS.md) también se comprobó de forma directa que no había ciclos.
