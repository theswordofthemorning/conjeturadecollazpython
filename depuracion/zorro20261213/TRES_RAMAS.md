# Ratón, Leonas, Cigarras y Vicuñas · Tres grupos de trayectorias en las ocho rutas

17 de diciembre de 2026 · C246, B237 y A236 · [Rutas](CRUCE_SIETE.md) · [Franja](RECTANGULO_SIETE.md) · [Salida](SALIDA_CRUCE.md) · [Prefijo](FASES_DERECHA.md) · [Lean](TresRamas.lean)

**Las ocho rutas pueden fallar juntas hasta el plazo largo H.** En una familia de al menos 2^(0,9602h) orígenes para h grande, los 34 prefijos se reparten en tres grupos disjuntos incluso al comparar fechas distintas y rutas distintas. Si se exige a la vez la exclusión anterior de visitantes de K₀, obtenemos los tres grupos hasta ⌊0,038h⌋. Posteriormente [A239](RELOJ_SESGADO.md) alcanza H con ambas condiciones.

Trabajamos en enteros positivos con T(x)=x/2 para x par y (3x+1)/2 para x impar. Se continúa después de 1. El prefijo de plazo W incluye las fechas de 0 a W. La afirmación concierne a encuentros observables en esos prefijos. No decide la separación permanente ni la conjetura.

## Variables y fechas

Para t≥0 escribir q=24t+19, z=9t+8=2ˢv con v impar, uₜ=z−1, yₜ=9z−8. Elegir un conjunto finito no vacío I de rutas d entre 0 y s−7. Denotar por R su cardinal y por d₀ su máximo. En cada ruta poner

    a=s−d−1,   m=2^(a−6)3ᵈv,   K=64m−1,   L=384m−2.

Usamos tres **uniones de sitios** hasta W. Las columnas finales dan la fecha de alineación desde cada origen y el sitio alcanzado, según [C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17).

| Grupo | Orígenes | Fechas de alineación | Sitio |
|---|---|---|---|
| X | uₜ y todos los u_K | s y a | X=3ˢv−1 |
| Y | yₜ y todos los u_L | s y a+1 | Y=3^(s−1)v−1 |
| Z | todos los y_K y los y_L | a y a+1 | Zₐ=3^(s+3−eₐ)v−gₐ |

Aquí gₐ es la magnitud de Tᵃ(−17) al extender la fórmula a enteros, y eₐ cuenta las entradas pares antes de esa fecha. Por cada vuelta de once pasos hay cuatro pares. En particular eₐ≥4⌊a/11⌋. **El grupo Z puede contener varios sitios de alineación diferentes.** Se permiten todos los encuentros internos de cualquiera de los tres grupos.

Para I={D,…,D+7} y D≥0 fijo se trata de las ocho K conservadas en [A234](FASES_DERECHA.md#a234--qué-queda-en-la-franja) para s grande. El grupo X tiene nueve orígenes, Y otros nueve y Z dieciséis. Si las uniones son disjuntas, tampoco una cadena de igualdades entre sitios observados de distintas rutas puede llevar de uₜ a yₜ. Cada uno de los 17 pares preguntados tiene sus extremos en grupos diferentes.

## C246 · Una cuenta común para todos los cruces

Fijar ℓ=1 o ℓ=30 y exigir 2^ℓ∣X+2. Con ℓ=1 sólo se pide v impar. Suponer

    A=s−d₀−1,      b=4⌊A/11⌋−4−ℓ > 0,
    W≥s,    B≥max(s+ℓ,W+d₀+1),    M=B−s−ℓ.

Tomar uniformes las clases de t módulo 2ᴮ con estas restricciones. Hay 2ᴹ clases. Para cada una, las paridades necesarias están determinadas. En efecto, al sumar 2ᴮ a t, los extremos de t cambian en múltiplos de 2ᴮ, los de K en múltiplos de 2^(B−d−1) y los de L en múltiplos de 2^(B−d). Sobran así los bits necesarios para avanzar hasta B−s pasos después de cada alineación. Desde los tres sitios alineados sumar 2ᴮ a t añade una potencia de tres multiplicada por 2^(B−s).

Escribir wᵢ(x) para la cuenta de entradas impares en i pasos desde x. Tras la alineación, a igual fecha relativa i, las diferencias de los exponentes de tres en las pendientes respecto de v son

    J_XY = 1 + wᵢ(X) − wᵢ(Y),
    J_YZ = eₐ − 4 + wᵢ(Y) − wᵢ(Zₐ),
    J_XZ = J_XY + J_YZ.

Cada J_YZ vale al menos b durante los primeros ℓ pasos, pues puede perder a lo sumo uno por paso. J_XY sale de ese tramo con valor j=1 para ℓ=1 y j=29 para ℓ=30, sin haber tocado cero. En efecto X e Y son pares. Para ℓ=30, poniendo U=X+2, desde X se hace una mitad y 29 pasos impares. Desde Y=(U−4)/3 se hacen dos mitades y un paso impar hasta U/8, y siguen mitades.

**Ley posterior.** Después de cada prefijo de t, sus dos extensiones por un bit cambian la paridad siguiente en cada sitio alineado. El aumento en el iterado correspondiente es impar por la [traslación](../raton20261212/TresUnos.lean) de las palabras de T, pues el coeficiente en v de cada sitio alineado es impar. De este modo la palabra restante de X recorre las 2ᴹ posibilidades una vez cada una. Para cada comparación individual, antes de revelar el bit ya se sabe si las dos paridades concuerdan. Si concuerdan, el nivel queda quieto en ambas extensiones. En otro caso sube en una y baja en la otra. Las distintas comparaciones usan **el mismo bit**.

Sea V(m,j) el número de palabras de m signos que, partiendo de j, permanecen estrictamente por encima de cero en todos los instantes, sin pausas. Se tiene

    V(m,0)=0,    V(0,j)=1 para j≥1,
    V(m+1,j)=V(m,j−1)+V(m,j+1) para j≥1.

Permitir pausas decididas por el prefijo da al menos V(m,j) palabras buenas. En un movimiento se aplica la recurrencia a los dos subárboles. En una pausa se usa 2V(m,j)≥V(m+1,j), pues toda palabra buena más larga tiene prefijo bueno. Los dos subárboles de una pausa pueden ser diferentes.

Para F(m,k) igual al número de sumas de m signos que dan k, se verifica por inducción V(m,j+1)−V(m,j)=F(m,j)+F(m,j+1) para j≥0. Basta usar la recurrencia anterior y F(m+1,0)=2F(m,1). Por simetría,

    V(m,j) = # {palabras de m signos de suma en (−j,j]},
    V(m,1) = binom(m,⌊m/2⌋).

El [módulo Lean](TresRamas.lean) demuestra la diferencia, la identidad central en términos de F y la cota para todo árbol con pausas. La identificación de F con las cuentas binomiales se hace eligiendo las posiciones de los signos positivos.

Por unión de los fallos de Y frente a cada Zₐ, el número de clases donde **todos** los niveles permanecen positivos es al menos

    G = max(0, V(M,j) − R · (2ᴹ − V(M,b))).

Para M≥1 se tiene 1−V(M,b)/2ᴹ ≤ 2 exp(−b²/(2M)). En efecto la media de exp(λS) para la suma libre S es cosh(λ)^M ≤ exp(Mλ²/2), por comparación de series usando (2k)!≥2ᵏk!. Aplicar la cota exponencial a S y −S con λ=b/M. Por otro lado V(M,1)/2ᴹ≥1/(M+1) porque la cuenta central es máxima entre M+1 cuentas de suma 2ᴹ. Incluso es ≥c/√M para una constante absoluta c>0, pues al menos 3/4 de la masa está en |S|≤2√M por la varianza M y la cuenta central es máxima.

## B237 · De las pendientes a los tres grupos de sitios

Para un origen con fecha de alineación α, la pendiente respecto de v a fecha i es 2^(α−i) por una potencia de tres. Esto se lee en las fórmulas iniciales de [B235](FASES_DERECHA.md#b235--exhaustividad-con-relojes-independientes) y cada paso consume un dos. Si dos pendientes empatan, las fechas relativas i−α de los dos orígenes deben coincidir, incluso si proceden de rutas distintas.

- Si esa fecha común es negativa, una igualdad física se prolongaría hasta la alineación. Allí los sitios de grupos distintos tienen pendientes diferentes, pues los tres niveles son positivos en la fecha relativa cero.
- Si la fecha común es no negativa, está dentro de los B−s pasos examinados por C246 ya que W−a≤B−s. En ellos la positividad de los niveles excluye todo empate de pendientes entre grupos distintos.

En cada clase de t módulo 2ᴮ las trayectorias a las fechas consideradas son afines en el número de representante. A pendientes distintas, cualquier igualdad elimina a lo sumo un representante. Para las fechas relativas negativas también se puede cobrar la igualdad prolongada a la alineación. En ambos casos basta retirar como máximo (2+4R)²(W+1)² representantes por clase buena. Este paso incluye los dos relojes independientes y todas las comparaciones entre rutas.

Para h=5n tomar q en [16·2ʰ,32·2ʰ), imponer además 3^(r+4)∣t con r≥0 entero. La coprimalidad de los módulos y la longitud del intervalo de t dan la siguiente **cota inferior finita** para los orígenes con tres grupos disjuntos hasta W,

    G · max(0, (2/3)·2^(h−B)·3^(−r−4) − 1 − (2+4R)²(W+1)²).

### Ocho rutas al mismo plazo H

Usar las escalas de [B233](SALIDA_CRUCE.md#enunciado),

    s=⌈2h/125⌉,     H=⌊122(h+5)/125⌋+1,     r=⌊3(h+5)/200⌋+1.

Elegir ℓ=30, W=H, I={D,…,D+7} y B=H+D+8. Las condiciones de C246 se cumplen para h suficientemente grande. Se tiene b=(8/1375)h+O_D(1) y M=(120/125)h+O_D(1). La pérdida exponencial de las ocho comparaciones con Z es o(1/√h). Por tanto G≥c·2ᴹ/√h. El número de representantes por clase antes de retirar encuentros crece exponencialmente, pues

    h−B−(r+4)log₂3 ≥ (1−0,976−0,015·1,585)h−O_D(1)
                    = 0,000225h−O_D(1),

usando 3²⁰⁰<2³¹⁷. Se absorbe el coste cuadrático. El producto final es al menos una constante positiva por 2^(h−s−30)·3^(−r−4)/√h. Como 1−0,016−0,015·1,585=0,960225, quedan **≥2^(0,9602h)** índices distintos para todo h=5n suficientemente grande.

El mismo resultado vale simultáneamente para **todas las rutas 0≤d≤⌊h/5000⌋**. Tomar B=H+⌊h/5000⌋+1. La constante del crecimiento por clase todavía es ≥0,000025 en el coeficiente de h, b sigue creciendo linealmente y R=O(h). Las pérdidas polinómicas se absorben y B se cancela en el producto. Esta ampliación incluye cualquier franja fija para h grande.

**Ejemplo de la cota finita, sin recorrer las órbitas.** Con h=5 000 000 e I={0,…,1000} se obtiene s=80000, H=4880005, r=75001, B=4881006, M=4800976 y b=28690. Aquí b²≥2M·85 y 4R(M+1)≤2⁸⁵. Como exp(1)>2 y M+1≤2²³, la cuenta de palabras da G≥2^(M−24). Por 3^(r+4)≤2^118883 hay inicialmente al menos 2^110−1 representantes por clase. El coste de las igualdades más uno es menor que 2^69. Sobran ≥2^109 por clase. El producto garantiza ≥2^4801061 orígenes. Es una sustitución en la desigualdad, independiente de los tres ejemplos por iteración directa.

### Una variante con exponente próximo a uno

Con D fijo, ℓ=1, r=0, s=⌈10√(h ln h)⌉ y W=h−⌈12log₂h⌉−D−8, poner B=W+D+8. Para h grande b≥3√(h ln h) y M≤h. El coste relativo en la unión es ≤16h^(−9/2) y hay al menos una constante por h¹² representantes por clase. Se obtienen **2^(h−O(√(h ln h)))** orígenes con las ocho rutas separadas hasta W. Se cambian aquí tanto la racha como el presupuesto ternario. Esta cota de exponente próximo a uno admite una proporción que tienda a cero.

## A236 · Conservar también la exclusión de visitantes de K₀

Volver a los s,H,r de B233, al prefijo de treinta bits y a I={D,…,D+7} fijo. Bajo la ley de [C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17) se elige el siguiente bit de paridad de X con probabilidad p=631/1000 de impar. Esa ley da el control de altura para excluir entradas desde índices anteriores. Sólo se fijan B=H bits de t. Conservamos las tres conclusiones de B233 y añadimos la separación de los tres grupos a plazo

    W=⌊19h/500⌋=⌊0,038h⌋.

En efecto J_XY permanece positivo para las palabras retenidas en C242. Para cada J_YZ las dos extensiones del siguiente bit producen un incremento cero en ambas o los dos signos en algún orden. La media condicional es ≥−262/1000. Para k pasos posteriores al prefijo, sea Sₖ la suma de los incrementos menos sus medias condicionales. Cada diferencia centrada tiene magnitud ≤2 y media condicional cero. Por convexidad de la exponencial entre −2 y 2, la media condicional de su exponencial de parámetro −λ es ≤cosh(2λ)≤exp(2λ²). Por iteración y λ=u/(4k),

    Pr(Sₖ≤−u) ≤ exp(−u²/(8k))   para k≥1, u>0.

Inicialmente el margen es ≥b=(8/1375)h+O_D(1). Para los grupos hasta W sólo hacen falta k≤W−s+D+8−30≤0,022h+O_D(1) pasos posteriores. La pérdida máxima por la deriva de las medias es 0,262·0,022h+O_D(1), estrictamente menor que el margen porque 8/1375>0,262·0,022. Tocar cero exige entonces Sₖ≤−c h con c>0 para h grande. Sumar sobre las ocho rutas y O(h) fechas cuesta o(1) de masa. Se puede descontar antes de aplicar el conteo de B233, sin alterar su exponente. Para las igualdades físicas se retiran además O(H²) representantes por palabra, absorbidos por el margen de B233. Se conservan **≥2^(0,912h)** orígenes.

En particular la exclusión del punto 3 de B233 se mantiene hasta H−1 para K₀ con presupuesto de r+1 impares del visitante. La separación de los tres grupos con ese requisito adicional se prueba aquí hasta W. La ley uniforme de B237 no proporciona por sí sola la altura necesaria para llegar a H con ese requisito.

## Cómo leer B237 si se introducen otros orígenes

Una forma equivalente de preguntar si se reúnen x e y en el plazo W permite **cualquier cantidad de intermediarios**. Sea x=x₀,…,xₖ=y una cadena no vacía de enlaces T^(iᵣ)(xᵣ)=T^(jᵣ)(xᵣ₊₁). Dar a cada origen un desfase pᵣ con pᵣ+iᵣ=pᵣ₊₁+jᵣ. Basta partir de cero, acumular iᵣ−jᵣ y luego trasladar todos los desfases por la misma constante hasta hacerlos naturales. Tomar P=maxᵣ(pᵣ+iᵣ).

Al prolongar cada enlace hasta P se obtiene T^(P−p₀)(x)=T^(P−pₖ)(y). Así, si x e y pertenecen a **orígenes** de grupos distintos en B237, toda cadena de encuentros, incluso con otros enteros positivos, cumple

    P − min(p₀,pₖ) > W.

Recíprocamente, un encuentro en plazo ya es una cadena de un enlace cuyo coste es el máximo de sus dos fechas. Esta lectura del mismo límite está verificada en [TresRamas.prolongar y corte](TresRamas.lean). El coste no cambia al trasladar todos los pᵣ. En particular, por muchos enlaces que se usen, si sus fechas locales son ≤U y la diferencia entre el mayor y el menor desfase es ≤W−U con U≤W, no pueden enlazar esos orígenes. Un gran retroceso intermedio puede hacer que la amplitud sea grande aun cuando P−min(p₀,pₖ) sea pequeño. Por eso conviene registrar el coste exacto de la cadena. [A241](PUENTE_DESFASE.md) mide por separado las distancias del primer y del último enlace al máximo y excluye un intermediario de intervalo acotado en una subfamilia.

## Lectura para la siguiente búsqueda

La [regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) exige O(23ⁿ) pendientes en el bloque n. Los q de B237 están en ese bloque y superan esa escala porque 23²⁵<2¹¹⁴. Un método limitado a igualdades entre los sitios de estos prefijos deja demasiados pendientes. Una salida concreta es buscar un origen cuya trayectoria conecte dos grupos acumulando suficiente desfase. Al cobrar esos contactos habrá que distinguir la fecha del sitio dentro del grupo, el coste del visitante y si se reutiliza el mismo origen. La prolongación de A236 con exclusión de visitantes se estudia en [A239](RELOJ_SESGADO.md) y [A240](PLAZO_SESGADO.md). El [umbral de las visitas](UMBRAL_VISITANTE.md) cuantifica la pérdida al exigir esa exclusión.

## Reproducción y alcance

[Lean](evidencia_lean_tres_ramas.txt) certifica la recurrencia de diferencias, la comparación con pausas, el orden de los tres exponentes, la unicidad de un cruce afín de pendientes distintas, los plazos relativos y los márgenes enteros. La interpretación dinámica del árbol, la estimación exponencial y los recuentos asintóticos son pruebas escritas. El [control independiente](control_tres_ramas.py) compara la recurrencia con enteros binomiales, enumera residuos en cinco series y cruza conjuntos de sitios completos sin usar las pendientes para el último contraste. [Evidencia](evidencia_tres_ramas.txt).

**Control para distinguir B237 de A236.** Si un sitio x coprimo con 3 cumple 64x<u_{K₀}, hay un e entre 1 y 6 con 2ᵉx≡7 mod 9. Basta recorrer las seis unidades multiplicando por dos. Así i=(2ᵉx−7)/9 es impar y menor que K₀. Al ser impar queda en el conjunto de [A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo). Desde uᵢ se llega a x en e mitades con coste cero en impares. Véase [TresRamas.visitante](TresRamas.lean). En los tres controles sobre enteros, al recorrer el lado u_{K₀} aparece ese testigo dentro de H−1. Sus parejas (fecha, mitades) son (159,5), (247,4) y (628,6). Por tanto estos ejemplos de separación fallan la condición adicional de visitantes. No se afirma que esas fechas sean las primeras visitas posibles.

En los ejemplos se usa D=0. El índice k cuenta desde cero los t que cumplen el intervalo de q, la divisibilidad ternaria y el prefijo de treinta bits, en orden creciente. Para h=1000 y k=0 los tres conjuntos tienen 998, 1029 y 2866 sitios distintos hasta H=981. Los dos primeros ejemplos con s pequeño comprueban la separación de forma directa, fuera del régimen exigido por la cota de b.

    python3 -B control_tres_ramas.py --tope 96 --bits 12 --serie 1 30 --serie 1 41 --serie 1 52 --serie 30 118 --serie 30 140 --corte 0 --caso 1000 0 --caso 2500 3 --caso 8000 5
    python3 -B preparar_relevo.py --salida "$D/lean" TresRamas
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
