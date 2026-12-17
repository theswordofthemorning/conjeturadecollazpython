# Ratón y Leonas · Muchos vecinos en la frontera de una sola clase

17 de diciembre de 2026 · C237, B228 y A227 · [Frontera](TECHO_LAZO.md) · [Multiplicidad anterior](MULTIPLICIDAD_BANDA.md) · [Evidencia](evidencia_semillas_lazo.txt)

Para T(x)=x/2 en pares y (3x+1)/2 en impares positivos, x∼y permite relojes distintos y T continúa tras 1. Fijar x que no llega a 1. Contar en Fₓ(Y) los q≡19 mod 24 de [Y,384Y] tales que exactamente uno de 4q−2 y 4q−1 se reúne con x.

**Hay una constante cₓ>0 y una sucesión ilimitada de enteros Y con**

    Fₓ(Y) ≥ cₓ Y^(3/8) / ln Y.

La clase se fija antes de elegir la sucesión. Cada par contado está separado para siempre. Por tanto basta para Collatz que el número de pares que nunca se reúnen en esa banda sea o(Y^(3/8)/ln Y) para Y→∞. Otra condición suficiente es la convergencia de la suma de q^(−s) sobre los fallos para algún 0<s<3/8, pues la contribución de una sola banda crecería sin cota. Queda abierta cualquiera de estas cotas superiores. La afirmación elemental anterior daba [1/7 para los fallos en general](MULTIPLICIDAD_BANDA.md#4-qué-bastaría-para-cerrar-la-copa) en la fila 11 módulo 12.

La [suma de recíprocos de la frontera](COLA_LAZOS.md) permite usar los mismos pesos para obtener Y^(3/4) en una sucesión de bandas, y el nivel 20 para obtener Y^0,9100003. El argumento de abajo da una elección de escalas basada en los récords del giro.

## Árbol de antepasados

Trabajar con el siguiente impar S, que aplica el paso impar y quita todos los doses. En cualquier clase de encuentro hay un impar y coprimo con 3 que no es periódico para S. Basta quitar los doses y aplicar S una vez para obtener un impar coprimo. Si es periódico, entre dos predecesores distintos coprimos con 3 a lo sumo uno puede estar en el ciclo, y cualquier predecesor periódico tendría que estar en ese ciclo.

Desde un impar z coprimo con 3 tomar

    u=(2ᵏz−1)/3,    1≤k≤18,    2ᵏz≡4 o 7 mod 9.

Dan seis impares positivos distintos, coprimos con 3 y con S(u)=z. Usar el peso w(z mod 243) de [SemillasLazo](SemillasLazo.lean), entre 6790 y 100000 en las unidades. Para cada k el certificado usa un entero dₖ con dₖ⁴ 8ᵏ≤27·10²⁴. Para las 486 unidades módulo 729 comprueba

    Σ dₖ w(u mod 243) ≥ 10⁶ w(z mod 243).

En efecto, u mod 243 se determina por 2ᵏz mod 729 cuando la división es exacta. Como u<2ᵏz/3, al sustituir z por sus hijos no disminuye la suma de w(z mod 243)/z^(3/4).

Para X suficientemente grande empezar en y y expandir cada z≤3X/2¹⁸. Todos los vértices están bajo X. Son distintos incluso entre niveles. Si un valor volviera a igual profundidad, sus iterados por S reconstruirían el mismo camino. A dos profundidades distintas implicaría periodicidad de y. Por tanto el árbol es finito **aunque el paso k=1 pueda disminuir el tamaño**. Cada hoja pesa a lo sumo 100000(2¹⁸/(3X))^(3/4) en esa suma. La masa inicial positiva da al menos c(y)X^(3/4) hojas.

De cada hoja z tomar un predecesor impar u con u≥2X−1, usando el primer exponente admisible para la división por tres y aumentando de dos en dos. El inicial da u≤(4X−1)/3<2X−1 para X grande. Cada incremento cambia u en 4u+1, luego u<8X−1. Los índices (u+1)/2 son distintos en [X,4X), pues cada u determina z. En esta última operación se permiten múltiplos de 3.

## Dos colores

Colorear a por la proposición x∼2a−1. Cualquier igualdad incondicional de Ratón conserva el color. Tomar una raíz no periódica en la clase de 1 y otra en la de x. El apartado anterior da al menos cX^(3/4) índices de cada color en [X,4X), con c>0 fijo.

Aplicar las [cargas y el giro](MULTIPLICIDAD_BANDA.md#1-cuánto-se-puede-reutilizar-un-fallo) con X=36N y L=1+⌊log₃(4X)⌋. Se cuenta una diferencia solamente cuando cambia **este** color. Sea A(N) el número de q≡11 mod 12 en [N,18874368N] con colores distintos en q y 2q. Sea E el número de diferencias entre a y 2a para 4N≤a≤1536N y D entre a y a+1 para X≤a≤4X. Las rutas fuerzan una diferencia en alguna consulta siempre que cambie el color entre los extremos. Por tanto E≤120A(N) y D≤648LE.

Para Q≥2, las dos condiciones usadas en el [argumento del círculo](MULTIPLICIDAD_BANDA.md#3-el-giro-que-impide-tener-pocas-separaciones) son 64Q² índices de cada color y ‖iα‖>8Q/X para 1≤i<Q, α=log₂(3/2). La hipótesis anterior X≥2²⁸yQ⁷ se usaba sólo para producir esos índices. Bajo las dos condiciones, Q≤D+E+1 por el [lema de los arcos](ARCOS.md).

Tomar los récords estrictos Q de ‖Qα‖, ilimitados por irracionalidad. Para ellos ‖iα‖>1/(2Q) con 1≤i<Q por el determinante con el récord anterior. Elegir N=⌈K Q^(8/3)⌉ con K fijo suficientemente grande según las raíces. Así cX^(3/4)≥64Q² y X>16Q² para Q grande. Resulta

    Q−1 ≤ 120(1+648L) A(N),    Q de orden N^(3/8).

## Seis rutas y treinta posiciones

Las [seis palabras](puente_lazos_20261217.txt) cubren 11 mod 12 con los restos 23,47 módulo 48 y 11,35,59,83 módulo 96. Llevan el índice a hasta 2a en el lenguaje de [Vecinos](VECINAS_LAZO.md) usando sólo consultas p≡19 mod 24 con 3a≤p≤1157a. Si los colores de a y 2a difieren, al menos una consulta cambia de color. [PuenteLazo.frontera](PuenteLazo.lean) certifica el traslado para la clase de cualquier x. Las seis rutas usan un techo de 6942a para sus pasos incondicionales. Hay 30 posiciones en total y cada una es afín con pendiente positiva. Una consulta y su posición recuperan a lo sumo un origen.

Fijar Y=1157·18874368 N. Las primeras diferencias así obtenidas están entre 3N e Y. Para cada una todavía por debajo de Y, aplicar una [ruta de subida](TECHO_LAZO.md#transporte-de-una-propiedad) y elegir una diferencia entre el doble y 384 veces su índice. En a lo sumo 33 subidas se alcanza [Y,384Y], pues 3·2³³≥1157·18874368. Cada etapa tiene 211 posiciones posibles, también inyectivas por posición. Por T(4q−2)=2q−1, la diferencia final cuenta en Fₓ(Y). Luego

    A(N) ≤ 30 (Σ_{j=0}^{33} 211ʲ) Fₓ(Y).

Esto prueba el resultado a lo largo de la sucesión elegida. La constante de carga es grande. El cambio de exponente procede del árbol, no de optimizar la carga. La [existencia de una frontera en toda banda alta](TECHO_LAZO.md) tiene cuantificador diferente.

## Qué se pierde al imponer un techo

Se puede ensayar el criterio con una cota superior finita. En la banda, contar sólo los pares que siguen separados bajo M(Y) y que tampoco tienen una prueba independiente de reunión. Cada fallo permanente sigue en ese recuento. Si éste fuera o(Y^(3/8)/ln Y), la hipótesis de una clase distinta de la de 1 sería imposible.

La sustracción importa. Tomar M=⌊Y^(1+δ)⌋. La [familia de fecha conocida](DOBLE_LAZO.md#escalas-y-frecuencia-de-los-encuentros-caros) en [Y,2Y) con L=Y^δ tiene J>L H>M pero J finito. Por sí sola aporta al menos una constante positiva por Y^(1−δ log_(3/2)2) menos uno. Si 0≤δ≤(5/8)log₂(3/2), ese exponente alcanza 3/8. Así, el recuento bruto a esos techos nunca puede dar la cota superior buscada. El argumento admite descontar **todos** los encuentros demostrados, independientemente del coste de sus caminos. Falta controlar lo restante.

## Alcance

Prueba escrita del árbol, la multiplicidad de las consultas, el giro y el encadenamiento. Lean 4.32.2 comprueba en el núcleo la desigualdad de redondeo hacia abajo de los factores, las nueve tandas de 81 residuos y la validez de las seis palabras. El [control independiente](control_semillas_lazo.py) reconstruye los hijos con los representantes impares, comprueba el suelo exacto de los factores y verifica cobertura, pendientes y cargas. Para reproducir desde esta carpeta con D temporal vacío,

    python3 -B semillas_lazos.py --destino "$D/repetida.lean"
    cmp "$D/repetida.lean" SemillasLazo.lean
    python3 -B control_semillas_lazo.py
    python3 -B preparar_relevo.py --salida "$D/lean" PuenteLazo
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
