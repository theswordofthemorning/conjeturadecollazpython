# Vicuñas. Cuántos trits bastan para imponer la ventana sin menores

En las [dos referencias óptimas](OPTIMO_DE_LA_PROGRESION.md), basta exigir qx≡r módulo 3ᴹ con

    M=max(2, ⌈(D−1) log₃2⌉).

Se mantienen x≡−1 mod 2^(H+3), H≥2, D≥8 y x≥(1+r/q)(1+2ᴰ). Siguen valiendo simultáneamente el menor visitante de 3 mod 24 igual a 64x+35 y la [lista completa de cuatro orígenes](VENTANAS_SIN_MENORES.md) hasta 2x. El nuevo módulo garantiza ambas conclusiones incluso cuando el siguiente trit de x ya difiere del de r/q.

## Usar la propia lista para impedir el gasto de otro trit

Para h<j el argumento firmado de la ficha del óptimo sólo usa la rampa binaria de x. Para h≥j se cortan los últimos j pasos como allí. En el corte se comparan el numerador físico y el de referencia, separados por (qx−r)3ᵛ. El corte positivo b=(r+q)3ᵛ−qd y el camino firmado desde −d siguen siendo enteros por la comparación de la órbita física con −1. En particular, esta primera parte no requiere D+1 trits de coincidencia con r/q.

Mientras se invierten los t=h−j pasos restantes, tras l inversiones con sₗ impares la diferencia escalada es (qx−r)2ˡ3^(v−sₗ). Supongamos que sₗ−v llega a M por primera vez. Hasta esa inversión inclusive, cada numerador de referencia es entero. Antes de una inversión impar queda al menos un trit de coincidencia y la división es legal. La diferencia contiene 2ˡ tras l inversiones, por lo que se conservan las l paridades al volver hacia delante con el mapa T_q. El origen parcial es positivo por la exclusión ya certificada de entradas desde negativos al corte b. Este camino parcial **sin restricción de origen** es por tanto uno de los candidatos exhaustivamente enumerados en la referencia, con coste

    Rₗ = 2ˡ/3ᴹ ≤ 2ᴰ/3ᴹ ≤ 2.

Los únicos costes de ese inventario con h≥j son 1, 4/3 y 2. El denominador reducido de Rₗ es 3ᴹ≥9, imposible en los tres casos. Aplicar el argumento a un camino parcial es legítimo porque el inventario se obtuvo directamente en las órbitas enteras de T_q para todos los relojes, sin depender del x físico que se quiere certificar.

Así, durante todo el tramo queda al menos un trit de coincidencia. En particular, al final se conserva 3∣a₀ si el visitante físico pertenece a 3 mod 24. Se recuperan tanto el inventario restringido como el libre, y se aplican sin cambio sus cotas de tamaño. [Lean](VicunasPrecisionDelCoste.lean) certifica las tres incompatibilidades de denominadores. El argumento de parada en el primer trit gastado tiene prueba escrita.

## Tamaño de los ejemplos y cantidad de semillas

La [altura del menor representante](ALTURA_DE_LAS_CLASES.md) precisa el tamaño de los primeros ejemplos y el [umbral de la rampa](UMBRAL_DE_LA_RAMPA.md) permite usarlos desde el inicio cuando H≥D−1. La precisión tampoco se puede reducir arbitrariamente en una ventana fija. Con H=3 y D=18, siete trits de la primera referencia son insuficientes. El entero x=37 478 527 cumple la rampa binaria y el umbral de tamaño, y 6385x−737902 es divisible exactamente por 3⁷ como potencia de tres. El origen menor 27 730 559 llega en 18 pasos a T(x)=56 217 791. Nuestra cota suficiente a ese plazo es de once trits. Este fallo se repite para todo k≥0 al sumar 64·3¹¹k al destino y 2²³k al origen. En el tramo de 18 pasos se conservan las paridades y sus doce impares añaden 32·3¹²k al sitio de encuentro, exactamente el incremento de T(x).

Para H=D=L≥8, el período combinado P=2^(L+3)3ᴹ es menor que 12·4ᴸ. Hay un x en [P,3P) que cumple la congruencia con valoración exactamente M. Basta tomar el primer representante sobre P y, si coincide también en el siguiente trit, sumar P una vez. En estas dos referencias P supera el umbral físico para L≥8, pues 3ᴹ≥2^(L−1) y r/q<116. Por tanto hay un ejemplo de tamaño <36·4ᴸ para todo L. Conocemos su ventana por la construcción. En L=4096 este procedimiento da un entero de 8196 bits que llega al 1 en **54 649 pasos**, comprobados por iteración directa.

En cada octava [X,2X), para L=⌊γ log₂ X⌋ con 0<γ<1/2 fijo, hay al menos c X^(1−2γ) enteros diferentes con la lista de cuatro visitantes y el coste óptimo. En efecto, caben al menos ⌊X/P⌋ representantes de la clase y el umbral físico es O(X^γ). La cuenta cuantifica cuántas ventanas hay sin suponer convergencia en esa población.

También existen infinitos ejemplos garantizados convergentes en cada clase comprimida. En la construcción que sale a 2ᵏ se usa ahora B=H+3 y C=M. Para H=D=L, el orden modular que permite elegir k es O(3ᴸ2ᴸ)=O(6ᴸ). Escogiendo el primer k de su clase sobre el umbral lineal se obtienen x convergentes con L≥log(log x)/log 6−O(1).

La [construcción de muchas semillas críticas](ABUNDANCIA_DEL_ESCALON.md) mejora al imponer dos relojes G=max(37,⌊γL⌋) con la nueva precisión. Ahora ⌈log₂(3ᴹ)⌉=G+O(1) y quedan (1−2γ)L+O(1) bits libres, en lugar de (1−γ log₂6)L+O(1). Para el suelo h=L+⌊L/8⌋, el número de críticas con esos dos relojes libres de menores es al menos c X^η/√log X, donde

    η=(1−2γ) H₂(((9/8)log₃2−γ)/(1−2γ)),

si 0<γ<1−(9/8)log₃2. En este intervalo la proporción de impares libres está entre log₃2 y uno. Para γ=1/16 resulta **η=0,7237107774…**. El cambio procede de disponer de más bits libres para una misma ventana física.

El [programa](cotejar_precision_del_coste.py) fuerza una discrepancia en el primer trit omitido en ocho octavas de reloj y reconstruye árboles físicos completos en 8, 12, 20 y 32. También contrasta las parejas de la cota de abundancia en cuatro octavas de tamaño. La [salida](evidencia_precision_del_coste.txt) distingue las trayectorias físicas, los conteos garantizados y las identidades formales. El [reloj exacto](RELOJ_DEL_PRIMER_TRIT_LIBRE.md) determina ahora la precisión mínima M≥2 para cada H y D fijos en estas progresiones, para x suficientemente grandes. La [holgura asintótica](HOLGURA_DEL_RELOJ.md) crece sin cota. Falta determinar el coeficiente lineal óptimo.
