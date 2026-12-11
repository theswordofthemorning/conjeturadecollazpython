# Vicuñas y Cigarras. El trío intermedio en las familias de Weaver

Sea m=x+4 la semilla superior de una de las dos familias de [Weaver 179](https://rstation.ai/problems/collatz/papers/179/v1), con k≥1, J=34+20k y R=22+13k. La rampa inicial tiene ocho impares. El **cuarto vecino es el primer visitante absoluto** a fecha J según ese teorema. Aquí se pregunta si alguno de m−1,m−2,m−3 entra después, antes del descenso real D de m. En esta sección las probabilidades se entienden como densidades relativas dentro de la familia elegida, tomando primero el tamaño de la ventana a infinito para cada k.

    P(alguno del trío visita algún sitio de m antes de D) ≤ C ηᵏ,
    η = 3^(20·89584/179802)/2²⁰ = 0,0541737447… .

En consecuencia, la proporción que mantiene **al cuarto como único visitante entre los cuatro vecinos próximos** durante toda la excursión tiende a uno exponencialmente. El plazo del visitante es ilimitado. El primer descenso del candidato ocurre típicamente 2,91305…k pasos después de J. En cambio, cada cuantil fijo interior del plazo adicional hasta la primera visita del trío (dejando seguir al candidato después de D) tiene orden k². Este último resultado afirma un orden de cuantiles, sin identificar una distribución límite a escala k².

## Un ciclo auxiliar positivo que explica la escala

Use el modelo firmado [del trío hasta el descenso](CUARTO_PROTEGIDO_HASTA_EL_DESCENSO.md). Con A=545747, el mapa sobre numeradores del racional z/A divide por dos si z es par y toma (3z+A)/2 si z es impar. Con B=3967519, los tres entran en el mismo numerador 12046 tras 15 pasos y 8 impares. Con B=4114975 entran en 263800 tras 20 pasos y también 8 impares. En los primeros 20k pasos estos son realmente los bits fijados por el cilindro físico, ya que el menor tiene el mismo residuo módulo 2^(20k) que el racional firmado p=−B/A. Los tres sitios físicos coinciden en la fecha de entrada de cada caso: tienen el mismo valor en el modelo y el mismo peso, así que sus funciones afines de x son idénticas.

Los dos numeradores pertenecen a un mismo ciclo positivo. Desde 12046, al cabo de 68880 pasos con 34330 impares se obtiene 263800. Desde 263800, otros 110922 pasos con 55254 impares devuelven 12046. El ciclo tiene P=179802 sitios distintos, peso W=89584, numerador mínimo **7** y máximo 87379895452. Se cotejó por pasos y por saltos afines de nueve bits, usando T_A^b(2ᵇv+z)=3^s v+T_A^b(z). El ciclo vive en racionales de denominador 545747; no es un ciclo del atajo en enteros positivos.

Sea sₖ el peso del trío en J y ηₖ=3^(sₖ)/2ᴶ su pendiente física hasta esa fecha. Las últimas 34 ramas agregan entre cero y 34 impares. La periodicidad da

    sₖ=(20W/P)k+O(1),           ηₖ≍ηᵏ,
    Δₖ=R−sₖ=(272873/89901)k+O(1).

En efecto el resto de cualquier cantidad de ciclos tiene longitud menor que P. En la fecha J el candidato tiene ganancia gₖ=3ᴿ/2ᴶ. El aditivo d de la relación entre el sitio y del candidato y el sitio z del trío, y=3^Δₖ z+d, se obtiene evaluando en la referencia racional: d=Q_*−3^Δₖ z_*. El valor z_* es positivo y está uniformemente acotado, pues se parte de un numerador de un ciclo finito y sólo se aplican 34 ramas afines. Para k grande, Δₖ≥0, d es entero al evaluar en cualquier representante físico y ln(2+|d|)=O(k).

## Por qué la pendiente del trío acota sus visitas

Para cada k fijo, los bits de salida del sitio de encuentro y son justos a todo plazo finito dentro de la familia seleccionada por el teorema B.1 de Weaver. El sitio del trío también tiene bits justos: al recorrer la clase binaria de entrada, los dos sitios en J son funciones afines del índice de esa clase con coeficientes 3ᴿ y 3^(sₖ), ambos impares. El residuo de uno a cualquier precisión binaria determina por una biyección el del otro. No se pide independencia entre las trayectorias.

La ganancia futura del trío en bits justos es una martingala positiva de media uno, porque los multiplicadores 1/2 y 3/2 tienen media uno. Para que el trío llegue a un sitio del candidato antes de D a igual paso, su ganancia acumulada tiene que alcanzar uno en la comparación de pendientes. A plazos fijos, una pendiente estrictamente inferior a uno sólo podría alcanzar ese sitio para un número finito de semillas, pues el sitio del candidato es ≥m, y todos los aditivos están fijados. La probabilidad de cruzar desde ηₖ hasta uno no supera ηₖ por la desigualdad maximal de la martingala. Hasta J ya rige la exclusión absoluta externa. Para los tres desplazamientos fijos, las visitas con otros relojes tienen densidad cero hasta cada plazo finito del candidato. Después se elimina el plazo al tender a infinito: D es finita en la ley de densidad de esta familia por la deriva negativa de sus bits de salida. Así vale el extremo superior sin truncar el plazo del visitante. Lo mismo da min(1,ηₖ/u) para la primera entrada antes de que el candidato baje de um, con 0<u≤1.

La condición necesaria de recuperar la altura, considerada por sí sola en el modelo binario del trío, tiene probabilidad equivalente a c₁ηₖ, con 0,831837≤c₁≤0,831838, por las [dos leyes del primer cruce](../revision20261209/DOS_LEYES_PRIMER_CRUCE.md). Este equivalente corresponde al cruce de una altura; no se ha establecido una cota inferior del mismo orden para una visita al camino del candidato.

Por otra parte, el primer cruce bajo uno de la ganancia de m después de J comienza a altura logarítmica ln gₖ. Denote δ=ln2−(ln3)/2. Entonces

    (D−J−ln gₖ/δ) / (((ln 3)/2)√(ln gₖ)/δ^(3/2)) ⇒ normal estándar,

En efecto los incrementos justos tienen media −δ y desviación (ln 3)/2. A tiempo l, la diferencia entre la caída final y la mayor caída anterior está acotada en probabilidad uniformemente: por inversión de los l incrementos, tiene la ley del máximo hasta l del paseo de deriva negativa. Este máximo tiene cola exponencial por la martingala de ganancias. La binomial ordinaria en la fecha central da la fórmula de primer paso. La constante lineal ln(3¹³/2²⁰)/δ es 2,9130500758… . Condicionar además a que el trío permanezca fuera hasta D conserva la ley normal porque se quita una fracción que tiende a cero.

Al seguir las dos trayectorias después de J, el primer sitio de visita del trío con reloj ilimitado tiene en densidad la misma función de distribución a todo horizonte finito que el encuentro al mismo paso y peso. En las palabras del candidato protegidas no hubo visita previa. El [teorema de cuantiles de Cigarras](CIGARRAS_DISTANCIAS_CRECENTES.md#el-tamaño-de-cada-cuantil) da orden 1+Δₖ²+ln(2+|d|) para el plazo adicional. Sustituyendo los parámetros del ciclo queda el orden k².

## Cómo leer la fase para k grande

En el paso 20k sea v el numerador del trío y s su peso. Se recuperan por división con resto de 20k menos la fecha de entrada entre P. Sea r₁=7435082747 el residuo inicial de la cola inferior de 34 bits. El sitio físico del trío en el paso 20k tiene, módulo 2³⁴, el residuo

    v/A + 3^(s−13k)(r₁−p).

En efecto x=p+2^(20k)u en enteros 2-ádicos, y el sitio inferior después de los bucles es p+3^(13k)u≡r₁. Al usar esos 34 bits se obtiene el peso final exacto sₖ aun para k de billones. Cada 89901 valores de k el ciclo del trío vuelve a la misma fase; la ventaja de los extremos hasta el final de los bucles aumenta exactamente en 272873. En ambas anclas v₂(r₁−p)=8. Puesto que 3^(2²⁴)≡1 módulo 2²⁶, tomar 89901·2²⁴ vueltas de k conserva también el residuo para la cola final. Por tanto ηₖ/ηᵏ es una función periódica y positiva de k≥1; el argumento da un período, sin asegurar que sea el mínimo.

[Período y peso certificados en el núcleo de Lean](VicunasCicloDelTrio.lean) · [Cotejo por recorridos y bloques independientes](cotejar_ciclo_trio.py) · [Evidencia](evidencia_ciclo_trio.txt).
