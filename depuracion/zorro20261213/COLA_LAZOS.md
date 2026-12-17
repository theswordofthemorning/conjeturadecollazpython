# Ratón, Leonas y Cigarras · El peso de la frontera en todas las escalas futuras

17 de diciembre de 2026 · C238, B229 y A228 · [Las seis rutas](SEMILLAS_LAZO.md) · [Escalas](ESCALAS.md) · [Control](evidencia_cola_lazos.txt)

En los positivos usar T(n)=n/2 si n es par y (3n+1)/2 si es impar, incluso después de 1. Escribir x∼y si sus órbitas se encuentran con relojes independientes. Fijar x que no llega a 1. Sea Bₓ el conjunto de q≡19 mod 24 para los que exactamente uno de los enteros consecutivos 4q−2,4q−1 se reúne con x. Definir

    Fₓ(Y) = # (Bₓ ∩ [Y,384Y]),    Sₓ(Y) = Σ_{q∈Bₓ, q≥Y} 1/q.

**Con la tabla local de conos de nivel 20, para s=0,9100003 y alguna constante cₓ>0,**

    Sₓ(Y) ≥ cₓ Y^(s−1)     para todo Y suficientemente grande,
    Fₓ(Y) ≥ cₓ Y^s         para una sucesión ilimitada de Y.

Se admite Sₓ(Y)=∞. Sin usar esa tabla, las mismas conclusiones valen con s=3/4 por el árbol de 243 pesos. La segunda afirma una multiplicidad en bandas seleccionadas. La primera mira la cola completa desde cualquier corte alto. La clase de x es la misma en ambas afirmaciones.

Basta para Collatz acotar por o(Y^s) los pares sin reunión acreditada en cada banda al crecer Y. También basta que la suma de recíprocos sobre esos pendientes desde Y sea o(Y^(s−1)) **a lo largo de una sucesión ilimitada**. Este último criterio requiere controlar una cola infinita. Las dos cotas superiores están abiertas.

## De un cambio de color a una frontera

Poner χ(a)=1 si x∼2a−1 y 0 en otro caso. Se cumple χ(2a)=χ(3a). Llamar cambio al índice b positivo con χ(b)≠χ(⌈b/2⌉). Por T(4q−2)=2q−1, pertenecer a Bₓ equivale a χ(q)≠χ(2q) en la clase 19 módulo 24.

1. Las [dos tablas de hijas](DOS_HIJAS.md) dan, para cada cambio, un a≡11 mod 12 con χ(a)≠χ(2a) y b/16≤a≤6144b. Las igualdades incondicionales preservan el color. Si todas las demás aristas lo preservaran, la hija tendría el color de la madre.
2. Las [seis rutas](PuenteLazo.lean) transportan esa diferencia a un q∈Bₓ con 3a≤q≤1157a. En particular 3b/16≤q≤7108608b.
3. Una misma q recibe a lo sumo 108 cambios al escoger una ruta testigo por cambio. En la primera etapa, para a fijo, hay a lo sumo 27 posiciones compatibles entre 328. En la segunda, para q fijo, hay a lo sumo cuatro entre 30. En cada posición el argumento es una función afín de pendiente positiva, así que el valor consultado determina a lo sumo un origen. Multiplicar las dos cotas.

El [control entero](control_cola_lazos.py) reconstruye las afines por sus valores en 0 y 1. En cada posición con índice consultado mv+w≡r mod d, el entero que resulta de restar r y dividir por d pertenece a una clase módulo m/d. Se admite v negativo sólo para mayorar la carga. Cada módulo tiene únicamente factores 2 y 3. Entre las restricciones simultáneas de un valor, elegir una con máxima valoración binaria y otra con máxima valoración ternaria. Sus restos en esas potencias fijan los de todas las restricciones menores. El programa recorre esas parejas y cuenta las posiciones compatibles. El teorema chino permite realizar cada combinación de los dos restos.

Se hizo un segundo contraste para la cota por arriba. Ordenar las posiciones por módulo y resto y poner cada una en el primer grupo en que sea incompatible con todas las anteriores. Se obtienen 27 grupos para las hijas y cuatro para el puente. [CargaCola](CargaCola.lean) prueba que dos posiciones cuyos restos difieren módulo el máximo común divisor no pueden cumplirse a la vez. El núcleo de Lean comprueba los dos repartos para todo argumento. La extracción de las congruencias a partir de las palabras se hace en Python. Por separado, [HijasCola](HijasCola.lean) y [los dos árboles generados](tablas_cola_lazos.py) verifican en Lean el traslado desde cualquier cambio a la clase de x en el intervalo indicado en el paso 2.

## Una desigualdad sobre la cola

Si la suma de 1/q sobre Bₓ diverge, toda cola es infinita. Suponerla finita. Por el paso anterior la suma de 1/b sobre los cambios también es finita. Para casi todo t>0 el color χ(⌈2ʲt⌉) acaba siendo constante. En efecto, en (0,L] la longitud total con multiplicidad de los cambios de nivel j≥1 es

    Σ_{b cambio} Σ_{j≥1, b≤2ʲL} 2^(−j) ≤ 2L Σ_{b cambio} 1/b

para L entero. La serie finita implica que casi todo t cambia sólo un número finito de veces.

El color final es el mismo para casi todo t por [las dos escalas](ESCALAS.md#por-qué-aparece-una-sola-identidad). En breve, es invariante por duplicación y la igualdad χ(2a)=χ(3a) identifica los valores a escala 2 y 3 en el último tercio de cada celda. Esos tercios ocupan asintóticamente la tercera parte de cualquier conjunto medible fijo de medida finita. Por convergencia casi segura, el conjunto de desacuerdo de los límites tiene medida nula. En escala logarítmica los periodos 1 y log₂3 generan un grupo denso, de modo que un indicador medible con ambos periodos casi en todas partes es constante casi en todas partes.

Sea X=36N, N entero positivo. Contar en R los índices a de [X,4X) de color distinto del final. En las R celdas (a−1,a] casi todo punto debe cambiar alguna vez. A nivel j≥1, cada cambio b que afecte a estas celdas cumple 2ʲ(X−1)<b≤2ʲ(4X−1) y cuesta longitud 2^(−j). Por tanto b>2(X−1), su q asociado cumple q≥13N y la suma de longitudes por b es a lo sumo 8X/b. En consecuencia

    R ≤ 8X Σ_{b cambio, b>2(X−1)} 1/b
      ≤ 8X · 108 · 7108608 · Sₓ(13N).

[ColaLazos.finita](ColaLazos.lean) da la versión truncada para cualquier intervalo de índices (l,l+n]. En el nivel d se cobran también los sitios que todavía tienen el color opuesto al final. La prueba escrita de convergencia permite retirar ese resto después de dividir por 2ᵈ. No hace falta decidir cuál es el color final.

## Cuántos sitios deben cambiar

El [árbol de antepasados](SEMILLAS_LAZO.md#árbol-de-antepasados) da directamente al menos una constante por X^(3/4) sitios de cada color en [X,4X), tomando como raíces un representante no periódico de la clase de x y otro de la de 1.

Para el resultado más fuerte se usa el [control local de nivel 20](TABLAS_CONOS.md), conservado en [evidencia_conos.txt](evidencia_conos.txt). En esta tanda se reutiliza su mínimo de margen entre 1 162 261 467 filas. No se volvió a ejecutar el censo. Sean D=16777216, K=8387342 y m=62151264. Para cada fila de peso c≤K su numerador W cumple W≥Dc+m. Subir el exponente de 0,91 en δ=3/10⁷ multiplica los factores reales por al menos

    4^(−δ) ≥ 1−δ ln 4 > 1−21/50000000.

Aquí ln 4<7/5 se obtiene truncando exp(7/5) en grado 5. Los factores del certificado original redondeaban hacia abajo. Por tanto basta

    (50000000−21)(Dc+m) > 50000000 Dc.

Aun para c=K la diferencia es 152520678426144. [ColaLazos.margen y exponencial](ColaLazos.lean) verifican la aritmética. El argumento de [inducción uniforme](CONOS_UNIFORMES.md#5-aprovechar-el-margen) vale así con s=0,9100003. En cada clase elegir un destino positivo fijo coprimo con 3. Cada uno recibe al menos una constante positiva por N^s visitantes hasta N para N suficientemente grande. Por [el traslado de carga ocho](VENTANA_ESCALAS.md#1-conservar-todos-los-orígenes-al-pasar-a-una-banda), cada color ocupa al menos una constante por N^s índices en [36N,144N). Sólo se usa la construcción de traslado, sin hipótesis diofánticas externas.

En ambos casos R≥cN^s, pues uno de los dos colores es el opuesto al final. La desigualdad de la cola implica Sₓ(13N)≥c' N^(s−1). Para Y general tomar N=⌈Y/13⌉ y usar monotonía.

## De la cola a bandas de lazos

En cada intervalo [2ʲY,2^(j+1)Y) la contribución a Sₓ(Y) es a lo sumo Fₓ(2ʲY)/(2ʲY). Si a partir de Y todas las cuentas fueran menores que ε(2ʲY)^s, tendríamos

    Sₓ(Y) ≤ ε Y^(s−1)/(1−2^(s−1)).

Para ε suficientemente pequeño contradice la cota inferior. Esto da incluso una sucesión de inicios que son potencias de dos. No se deduce la cota de recuento en cada banda individual. El [argumento anterior de exponente 3/8](SEMILLAS_LAZO.md) conserva interés porque localiza sus bandas mediante récords de la rotación.

Para aplicar la prueba a pendientes, basta que cada fallo permanente permanezca en el conjunto contado. Si el certificado de reunión depende de Y, para la prueba por colas se necesita dominar la cola completa desde Y. Ningún corte de cómputo finito basta por sí solo. Las [reuniones caras con fecha conocida](DOBLE_LAZO.md) se pueden descontar.

## Objetivo por bloques de razón 32

Sea Uₙ el número de q≡19 mod 24 en [32ⁿ,32ⁿ⁺¹) que un procedimiento deja sin certificado de reunión de 4q−2 y 4q−1. El procedimiento puede cambiar entre bloques, siempre que cada reunión aceptada sea válida. Una condición suficiente para Collatz es que haya una constante C≥0 con

    Uₙ₊₁ ≤ 23 Uₙ + C·22ⁿ

para todo n suficientemente grande. Se puede redondear C hacia arriba y aumentarlo para cubrir los primeros bloques. Sumando C·22ⁿ⁺¹ a ambos lados, se obtiene Uₙ+C·22ⁿ≤(U₀+C)·23ⁿ por inducción. Para 32ⁿ≤Y<32ⁿ⁺¹, la banda [Y,384Y] cabe en los tres bloques n,n+1,n+2, pues 384<32². Así sus fallos permanentes son a lo sumo 553(U₀+C)·23ⁿ. Como 23¹⁰⁰<32⁹¹, es o(Y^0,91) y eso excluye una clase excepcional con la tabla de nivel 20.

Por ejemplo, bastaría asignar cada pendiente del bloque siguiente a uno del bloque actual con a lo sumo 23 asignaciones por receptor, dejando a lo sumo C·22ⁿ sin asignar. Resolver nueve casos de cada 32 en un barrido aislado no asegura esa relación entre bloques. Sin la tabla grande sirven 13 y 12 en lugar de 23 y 22, pues 13⁴<32³. [ColaLazos.bloques y bases](ColaLazos.lean) verifican la inducción condicional y las comparaciones enteras. Falta construir la asignación o probar la desigualdad por otro medio. Los [visitantes cortos](VISITA_SIETE.md) dejan demasiados pendientes incluso tras [eliminar los múltiplos de 36 del parámetro](RELEVO_SIETE.md).

## Reproducción

Desde esta carpeta, con D temporal vacío y Lean 4.32.2,

    python3 -B control_cola_lazos.py
    python3 -B preparar_relevo.py --salida "$D/lean" TablasCargaCola
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)

El argumento de medida, el encadenamiento de las cargas y las consecuencias asintóticas son escritos. El enunciado de la cola no depende de que x esté en un ciclo o en una trayectoria divergente. El control aritmético local en Lean no incluye la evaluación de los más de mil millones de filas.
