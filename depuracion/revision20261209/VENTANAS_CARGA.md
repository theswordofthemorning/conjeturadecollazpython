# Flamencas. En qué intervalos reaparece una carga de Collatz

*Vuelven a la misma laguna cada temporada.*

Frinkle y Nikzad estudian el mínimo de cada clase de carga y el conjunto elegible de sus impares congruentes con 2 módulo 3. Aquí se estudia la separación entre representantes sucesivos. Sea q un entero y fije también una progresión módulo 2ᵇ3ᵃ (a,b≥0). **Bajo los resultados de Leen y la hipótesis de densidad positiva de predecesores citada allí, todo intervalo [Y,1,065Y) suficientemente grande contiene al menos cY/√ln Y semillas de carga q en la progresión.** Más generalmente vale uniformemente en |q|≤K√ln Y, para cada K fijo. El mínimo Y y la constante c dependen de los parámetros fijos. La cota vale en particular para la clase elegible 5 mod 6. No se afirma un equivalente para un q aislado. [Frinkle–Nikzad, §6](https://hexagonmath.org/pdf/2612.00891v1). [Leen, Theorems A–C y apéndices B–C](https://doi.org/10.5281/zenodo.23252397). [Mazur, insumo de predecesores](https://proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/).

## Reloj y decodificación exacta

En la cuenca positiva B de primera llegada a 1, E es el número de pasos abreviados, O el número de entradas impares, λ=E−2O y R=log₂ρ con ρ el producto de 1+1/(3x) en los impares antes de 1. Pónganse A=log₂3, β=2−A=log₂(4/3), d=ln(4/3), μ=2/d. Para n∈B∩[y,2y), el [certificado local](PANDAS_ENTRADAS.md) da 1≤ρ≤C<3/2. Por tanto

    y·3ᴼ ≤ 2ᴱ = n·3ᴼ·ρ < 3y·3ᴼ,
    O = ⌊log₃(2ᴱ/y)⌋,       λ = E−2⌊log₃(2ᴱ/y)⌋.

La cota prueba simultáneamente unicidad y elección del piso, incluso en el borde inferior. Para n=1 ambos contadores valen cero. En un tramo abreviado de entradas distintas >1 y extremo conocido z, el mismo cálculo da O=⌊log₃(2ᴱz/y)⌋ en la octava de la semilla inicial. Si λ=q, otra forma exacta es log₂ n=q+βO−R. A carga y residuo fijos, aumentar O en uno multiplica la escala de n por 4/3.

## Ley local de la carga en toda la cuenca

Sea ν la medida límite de R de masa h=dens B del teorema A de Leen. Para t>0 defina k_t(z)=ln 2·Σ_{m∈ℤ} 2^(z+mt)·1_{z+mt<0} = ln 2·2^([z]_t)/(2^t−1), con 0≤[z]_t<t. Se emplea el extremo estricto de la suma. Escriba g_V(s) para la densidad normal centrada de varianza V. Condicionando a B∩[1,X), la distribución π_X de la carga satisface la siguiente convergencia en suma absoluta:

    Σ_q |π_X(q) − Ω(q−log₂ X)·g_{μ ln X}(q)| → 0,
    Ω(z) = (β/h)∫k_β(z−r) dν(r).

El perfil cumple 3 ln(4/3)≤Ω≤4 ln(4/3), tiene media uno en su período β y variación acotada. La convergencia en suma absoluta deja sin establecer una aproximación relativa para cada carga fija. El argumento para esta ley sólo usa el teorema A(c) de Leen, su convención de semilla uniforme condicionada y la cota local C<3/2. La estricta desigualdad global 4/3 mediante el récord externo no es necesaria para la fórmula.

**Deducción.** Para un intervalo [y,2y) ponga v=log₂(2y). Reste el teorema A(c) acumulado hasta y del acumulado hasta 2y y divida por y. El cambio de media y varianza entre y y 2y cuesta o(1) en norma ℓ¹ para la gaussiana del reloj: en |k−μ ln(2y)|≤M√ln y su cociente tiende uniformemente a 1, y después se hace M→∞ en las colas. El perfil que aparece para E=k es A∫H_A(k−v−r)dν(r), donde para cualquier período t se tiene

    H_t(s)=2k_t(s)−k_t(s+1)
          =2 ln 2 · Σ_m 2^(s+mt) · 1_{−1≤s+mt<0}.

En esta octava se agrupan los k según la carga decodificada. Para q y m=O la celda es k=q+2m, v−1≤q+βm<v−1+A. Hay a lo sumo cuatro m por q. Al evaluar H_A en k−v−r sólo puede contribuir el término de exponente q+βm−v−r. En efecto 0≤r≤log₂ C<A−1. La condición de la celda excluye los traslados por ±A, y si el exponente pertenece a [−1,0) la celda se cumple automáticamente. Por tanto, al sumar en m se obtiene H_β(q−v−r). Se pueden incluir enteros m negativos en la fórmula de conteos teóricos, pues en la zona central todos los m son positivos para y grande. Se ha usado la norma ℓ¹ del reloj porque reagrupar por una función no la aumenta.

Si u=q+βm−v, entonces β(k−μ ln(2y))=−Aq+2u con u en un intervalo acotado. La varianza del reloj es σ² ln(2y) con σ²=(A/β)² μ. En |q|≤M√ln y su peso gaussiano es (β/A) g_{μ ln(2y)}(q) con error relativo o(1) uniforme. Las colas siguen siendo gaussianas por la identidad de centro, la acotación de los perfiles y las cuatro celdas. Queda la aproximación en ℓ¹ para conteos de carga divididos por y con perfil β∫H_β(q−v−r)dν.

Por fin parta [1,X) en octavas con y=X/2^(j+1). Para j fijo la varianza puede cambiarse a μ ln X del mismo modo. Los j grandes tienen peso total O(2^(−j)) al truncar, tanto para la muestra como para el modelo porque H_β está acotado. La suma exacta Σ_{j≥0}2^(−j−1)H_β(s+j)=k_β(s) telescopa, también en las discontinuidades. Dividiendo por h se obtiene la ley afirmada. Como consecuencia, en toda ventana central |q|≤K√ln X salvo o(√ln X) de sus cargas, el histograma está a error relativo o(1) del perfil por la gaussiana (el perfil tiene cota inferior positiva). El caso de una carga individual necesita la cota puntual que sigue.

## Un intervalo que contiene muchos representantes de una carga prescrita

La cota puntual de octava del apéndice B de Leen se aplica también a conjuntos invariantes por la dinámica fuera de una base finita (última subsección de ese apéndice). Para W_y uniforme en los impares de [y,2y) y un conjunto así P de densidad positiva, da, uniformemente para |k−μ ln(2y)|≤W√ln y,

    Pr(W_y∈P, E(W_y)=k)
      ≥ A(ν_P * h_o^ε)(k−v) g_{σ² ln(2y)}(k−μ ln(2y)) − o(1/√ln y).

Aquí h_o^ε(s)=2 ln 2·2^(−t)χ_ε(t), t=[−s]_A, con χ_ε=1 en [ε,1−ε] y soporte en (0,1). La medida ν_P tiene masa dens P. Esta estimación inferior puntual es un insumo externo distinto de la aproximación ℓ¹. En particular vale para los predecesores ordinarios de un múltiplo diádico suficientemente alto de una unidad terminante z. El lema de Leen «Predecessors that avoid a bounded range» y su hipótesis de densidad positiva dan un conjunto P cuyos R pertenecen a [R(z),R(z)+η] para cualquier η>0. En esta aplicación se elige como objetivo un impar que pasa por el z solicitado cuando se necesita primera entrada en el mapa abreviado. La maniobra de evitar los valores bajos por un predecesor alto ya figura en ese lema de Leen. Nuestra [construcción anterior](PANDAS_CARGA_Y_RESIDUO.md) usaba un predecesor impar y la transferencia de Weaver.

Sea r₀=R(z). Suponga que un punto D=q+βm queda en el interior de [log₂ y+r₀, log₂ y+r₀+w] a una distancia ≥α de ambos extremos, donde 0<w≤1, α>0. Tome η<α/2 y k=q+2m. Todos los valores de r soportados por ν_P dan t=v+r−D en [1−w+α,1−α/2] dentro de (0,1). La convolución tiene cota inferior positiva, tomando ε suficientemente pequeño. Para |q|≤K√ln y, la identidad de centro anterior mantiene k en el intervalo central con una constante W fija. Al menos c y/√ln y enteros impares del conjunto tienen reloj k. Para esas semillas el único recuento impar posible es m: el intervalo de log₂ n+R en la octava tiene longitud ≤1+η<A y contiene D (se escoge también η<A−1). Por consiguiente todas tienen carga q y log₂ n=D−R está en el interior de la ventana solicitada. Este último paso estrecha el intervalo aunque la ley de Leen se aplique a una octava completa.

Para imponer también n≡r₂ mod 2ᵇ y n≡r₃ mod 3ᵃ se usa el [lema de dos inversas](FRONTERA_CARGA.md#dos-pasos-impares-permiten-prescribir-el-resto-de-la-semilla). Parta de un impar x en la octava con carga p=q−C₀ para una constante entera C₀ grande. El sucesor abreviado x′=(3x+1)/2 es coprimo con 3 y tiene carga p+1. El lema se aplica a x′ aun si es par: las dos divisibilidades construyen dos impares anteriores y se hace el corte en x′ antes de sus posibles divisiones siguientes. Para el prefijo binario se escriben t=Tᵇ(r₂), 0≤r₂<2ᵇ y o su recuento impar. El total s=q−b+2o−p−1+4 es fijo y se toma s>2·3^(a+o+1). Si f es el segundo exponente de la construcción, el inicio nuevo es exactamente

    n = D₀ x + c_f,       D₀ = 2^(b+s−1)/3^(o+1),
    c_f = r₂+(2ᵇ/3ᵒ)[(2^(s−1)−2ᶠ−3)/9−t].

Esto se sigue de 9v=2ˢx′−2ᶠ−3 y n=r₂+2ᵇ(v−t)/3ᵒ. Sólo hay un número fijo de f posibles, por lo que cada imagen tiene multiplicidad acotada. El camino desde n a x′ contiene un número acotado de pasos y sus entradas crecen al menos linealmente con x (finitas palabras afines). Como ρ(x′)=ρ(x)/(1+1/(3x)), se cumple R(n)=R(x)+O(1/x) uniformemente. El camino pasa por el objetivo de P para x grande. Se trabaja en y=Y/D₀. La identidad log₂ D₀=q−p+(o+1)β conserva la posición módulo β de la ventana; el desplazamiento c_f es acotado y cabe en el margen α. El coste de esta construcción es constante para las congruencias fijas, incluso variando la carga central.

## Separación multiplicativa y ejemplos

Sea S el cierre de los R(z) de unidades terminantes, proyectado en el círculo de longitud β. Sea G el tamaño de la mayor componente de su complemento, con G=0 si es todo el círculo. Para cada carga fija q y cada progresión módulo 2ᵇ3ᵃ, ordene sus representantes como n₁<n₂<… . Entonces, bajo los insumos puntuales y de densidad anteriores,

    limsup n_{j+1}/n_j = 2^G.

En efecto, para w>G, w≤1, todo arco abierto de longitud w corta el cierre S en su interior. La fase del arco deseado es la de los r con q+βm−r∈(log₂ Y,log₂ Y+w). Por densidad de los valores realizados en su cierre y compacidad del círculo, un número finito de unidades z basta para todas las fases con un margen interior uniforme α>0. Se aplican las pruebas anteriores; el mínimo de sus constantes es positivo. Para todo Y grande y |q|≤K√ln Y se obtienen al menos cY/√ln Y representantes en [Y,2ʷY). Si w>1 basta un subintervalo más corto. En particular el límite superior de la razón de sucesivos es ≤2^G (un hueco mayor contendría una ventana vacía de anchura intermedia).

Para w<G se toma una fase con margen en una componente abierta del complemento. Para q fijo hay ventanas [Y,2ʷY) vacías con Y arbitrariamente grande: en las unidades la fase está en S. En un no coprimo, su parte impar u divisible por 3 satisface R(n)=R(T_odd(u))+log₂(1+1/(3u)), con T_odd(u) coprimo con 3. Si u→∞ la distancia a S tiende a cero. Cada parte impar acotada proporciona como máximo una semilla por carga fija, por los doblados. Así los huecos persisten en toda progresión. Se obtiene el límite inferior para el limsup, también cuando G=0 por la cota trivial 1. La relación del soporte del residuo con los huecos de los **relojes** es el teorema B y el teorema de ventanas vacías de Leen; aquí los huecos son entre los **tamaños de las semillas de carga fija**.

Seis valores bastan para una cota numérica independiente del récord de demoras. En el orden dado, ρ(1),ρ(85),ρ(5),ρ(17),ρ(19),ρ(250817),4/3 son crecientes. El mayor cociente sucesivo es el último,

    (4/3)/ρ(250817) = 82332427790995606199171259/77371252455336267181195264
                      < 1,064122 < 1,065.

Los seis primeros son residuos de unidades y el último cierra la vuelta al círculo. Esto prueba el resultado inicial. Si además se importa el récord de demoras utilizado por Weaver, su cota uniforme exp(50667/10⁶+949/(3·2²⁰))·ρ(993)<1,3187 deja un hueco en el círculo, de modo que 2^G>1,011. La misma hipótesis hace no constante al perfil Ω: k_β crece estrictamente como 2^z en cualquier arco sin soporte, incluso después de promediar sus traslaciones por ν. La investigación local todavía no ha revalidado ese récord. [Weaver, lema 2 y comparación positiva](https://rstation.ai/problems/collatz/papers/196/v1).

**Una primera entrada prescrita.** Sea z=250817 o, más generalmente, una unidad de [196608,393216). Para cada η>0 y cada progresión dada, toda ventana [Y,4Y/3) suficientemente alta contiene ≥cY/√ln Y semillas de carga central prescrita cuya primera entrada bajo 393216 es z y con R(z)<R(n)<R(z)+η. Para verlo elija dos predecesores impares unitarios distintos yᵢ=(2^j z−1)/3, tan altos que sus residuos distintos quedan estrictamente dentro de dicha banda. Desde yᵢ el primer estado bajo el corte es z. Acote previamente todas las órbitas terminantes de las semillas menores que el corte para excluir una visita baja anterior a yᵢ (o eleve 2ˡyᵢ como en el lema de Leen para forzarla). Sus dos fases de residuo son distintas módulo β cuando se seleccionan suficientemente próximas. En el círculo, el mayor hueco entre dos puntos distintos es estrictamente menor que β. Por ello se dispone de un margen uniforme incluso con w=β, y las dos poblaciones de predecesores pueden tomarse tan estrechas que la construcción respeta tanto la banda de residuos como la primera entrada. Para cualquier w<β, escogiendo η<β−w aparecen infinitas ventanas vacías en esa banda por log₂ n=q+βO−R. El factor 4/3 es por tanto el umbral uniforme al poder pedir un residuo tan próximo como se quiera al de una entrada única.

**Evidencia finita.** La [comprobación entera](verificar_ventanas.py) decodifica E y O para los inicios menores que 2²⁰, coteja el núcleo periódico en sus extremos y verifica las seis anclas. En [2ᵇ,1,065·2ᵇ) para b=13,…,19 hay respectivamente 10, 0, 1, 19, 2, 187, 0 semillas de carga −12 congruentes con 5 mod 6. Los dos ceros muestran por qué no se extrapola un umbral efectivo desde el resultado asintótico. [Núcleos Lean 4.32.2](VentanasCarga.lean). La ley local y las deducciones de densidad tienen prueba escrita condicionada a los manuscritos citados. La [obstrucción de reloj extremo](PANDAS_RELOJ_EXTREMO.md) trata el residuo de una sola trayectoria y utiliza exclusivamente el certificado local.

## Rachas de Gao y Alpacas a carga prescrita

El resultado se extiende a bloques completos de cualquier longitud fija. La [prueba para rachas](RACHAS_CARGA.md) incluye el control cuantitativo de los inicios que quedan fuera y un ejemplo de carga −12.
