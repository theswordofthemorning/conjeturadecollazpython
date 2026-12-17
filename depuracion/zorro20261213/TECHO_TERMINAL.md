# Ratón, Leonas, Cigarras y Vicuñas · Mínimos bajo un techo de valores

17 de diciembre de 2026 · C165, B156 y A155 · [Lista libre](LISTA_TERMINALES.md) · [Evidencia](evidencia_techo_terminal.txt) · [Excursiones finitas](EXCURSION_FINITA.md)

## El obstáculo

Fijar M≥1. Usar **todos los positivos de 1 a M** y las aristas de las bajadas P, D, R y V en ambos sentidos, sin límite de longitud. Es un techo de valores. Se permite cualquier cantidad de fechas o cambios de sentido. Toda arista ordinaria de T entre estos vértices está incluida por P o R. Se usa T(x)=x/2 para x par y (3x+1)/2 para x impar, prolongado tras 1. Escribir Red M x y para la conexión y llamar mínimo al menor entero de una componente.

Para el terminal sₙ>1 con F(sₙ)=36n+27, la flecha de la lista se activa en cₙ=24n+17. Aquí F(a)=3ʳv si a+1=2ʳv con v impar. Llamaremos cerrada a la fuente sₙ cuando cₙ>M. Sólo contaremos fuentes dentro del grafo.

**Cada fuente cerrada pertenece a una componente distinta de la de 1 y de las de las demás fuentes cerradas. El mínimo m de esa componente es terminal y satisface 1<m≤sₙ. Cualquier recorrido que conecte m con un positivo menor tiene que pasar por encima de M.**

En particular, si Tʲ(m)<m, hay i<j con Tⁱ(m)>M. El argumento todavía vale si se admiten todas las inversas de las bajadas. Por sí solo no implica que alguna fecha j produzca la caída.

## Por qué las componentes son distintas

Autorizar las flechas con cₙ≤M. La [lista](LISTA_TERMINALES.md) empieza en la hoja inicial e(x) de prioridad R, a la hora A(x). Marcar x si se puede llegar por la lista al terminal cerrado s. El origen del reloj se puede desplazar arbitrariamente. Para una bajada x→y, el encierro de la lista lleva de la entrada de x a la de y, con el ajuste de reloj correspondiente. Se cumplen sus hipótesis porque toda bajada estricta desde x≤M queda bajo M.

El sucesor es único. Si la entrada de x llega a s, la entrada de y está en el mismo recorrido, antes de s o en el mismo s, pues desde s no sale ninguna flecha autorizada. En el otro sentido basta concatenar. Así la marca se conserva en cada arista y en su inversa. Una segunda fuente cerrada no podría llegar a la primera y desde 1 sólo hay esperas. [TechoTerminal](TechoTerminal.lean) certifica la separación.

Tomar el mínimo en cada componente marcada. Una bajada desde él daría un menor en la misma componente. Por tanto es terminal. [MinimosTecho](MinimosTecho.lean) formaliza la inyección desde las fuentes cerradas s≤N, para cualquier N≤M, a estos mínimos m≤N y la consecuencia para T.

## Una visita común por encima del techo

**Toda órbita de T iniciada en la componente de sₙ visita 27n+20.** Se tiene 27n+20>24n+17>M. La visita es a un valor preciso, aunque la fecha puede depender del origen.

Sea Q(x)=T²(F(x)−1), es decir, consumir la racha inicial de impares, la primera entrada par y un paso más. En cada bajada a→b la órbita de Q(a) contiene a Q(b).

- En R se conserva F. En V se tiene F(a)=3F(b) y F(b)≡3 módulo 4, de donde T²(3F(b)−1)=T²(F(b)−1).
- En P o D se tiene Q(a)=T(b), desde donde todavía se visita Q(b).

Así se puede recorrer cualquier ruta de bajadas conservando la inclusión de las colas de T. Para cada flecha sₙ→e(dₙ), con dₙ=18n+13, se tiene Q(sₙ)=T(dₙ)=27n+20. Desde T(dₙ) se alcanza Q(dₙ) y luego Q(e(dₙ)). Las visitas se concatenan siguiendo la lista autorizada hasta la fuente cerrada. [VisitaTerminal](VisitaTerminal.lean) formaliza la inclusión y la visita común.

## Ningún factor fijo basta

Sea k≥0. Para i=0,…,k tomar

    sᵢ = 2^(2k+3)·(12i+1)−1,    N = 96(k+1)4^k,    M = 9^(k+1).

Estos sᵢ son terminales distintos, todos menores que N. Aquí i enumera ejemplos y el índice de fuente es n=(F(sᵢ)−27)/36. En cada uno cₙ+1=2·9^(k+1)·(12i+1), así que cₙ>M. Cuando N≤M se obtienen k+1 mínimos diferentes, uno de ellos al menos k. Para k≥4 y k≥24C se cumple CN≤M, usando k²≤2^k. [FamiliaTecho](FamiliaTecho.lean) y [ExcursionTecho](ExcursionTecho.lean) prueban que para cualquier C natural hay mínimos arbitrariamente grandes m sin descenso bajo Cm. La [construcción posterior](EXCURSION_FINITA.md) fuerza también el descenso efectivo.

## Cuántas fuentes se pierden

Hay exactamente tantas fuentes cerradas hasta M como terminales mayores que 1 hasta M menos ⌊(M+7)/24⌋. En efecto, cada cₙ≤M aporta una fuente distinta y sₙ≤16n+11<cₙ. Por la [densidad de terminales](LEY_UNITARIA.md) esto da M/24+o(M) fuentes cerradas. El conteo no excluye componentes con ciclo sin fuente cerrada.

Más generalmente tomar M=CN con C entero fijo ≥1. Sea R el menor entero r≥2 con (3/2)^(r−1)>C. Entre los terminales 1<s≤N, la proporción de fuentes cerradas tiende a

    δ(C) = 2^(2−R) − (9C/2)·3^(−R).

Para r fijo, cₙ+1=(3/2)^(r−1)(s+1). La fracción que queda cerrada dentro de esa valoración tiende a la parte positiva de 1−C(2/3)^(r−1), por periodicidad de la clase de s. Ponderar por 2^(1−r) y sumar desde R. La cola se controla por 2^r∣s+1 en el primer exponente truncado. Es una prueba escrita. Da δ(1)=1/2 y δ(2)=1/6. Por la inyección, δ(C) es una cota inferior para el límite inferior de la proporción de terminales hasta N que no tienen camino a un menor bajo CN.

## Segundo cálculo

    python3 -B control_techo_terminal.py --techos 1024 65536 1048576 4782969 --visitas-hasta 65536

El [control](control_techo_terminal.py) une directamente cada vértice a todos sus hijos, con el mínimo como representante. Calcula F mediante pasos de T. Bajo 4782969 hay 199292 componentes y 199291 fuentes cerradas. En los cuatro cortes, las componentes se reparten entre las que tienen una fuente cerrada y la de 1. Bajo 1024 y 65536 se comprueban por separado 477 y 11443 visitas al valor común. Los conteos finitos y los axiomas se conservan en la [evidencia](evidencia_techo_terminal.txt).

La [caracterización de las componentes restantes](CICLO_TECHO.md) relaciona el exceso con los ciclos de T ajenos al 1.

Para techos de razón creciente, la [cuenta por primeras marcas](MINIMOS_ESCALA.md) da un equivalente en un intervalo de escalas.
