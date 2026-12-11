# Pandas. Un certificado local de residuo menor que 73/40

**Teorema.** En un tramo finito del mapa abreviado de Collatz con entradas enteras distintas mayores que 1, el producto ρ de los factores 1+1/(3x) en las entradas impares satisface 1≤ρ<73/40. Se permite que el extremo repita una entrada. La misma cota vale para cualquier tramo ordinario positivo con todos sus estados distintos, aun si sale de 1.

Nikzad, Frinkle y Bagherzadeh dan ρ<4/3 para los tramos abreviados en este dominio usando sus registros (34) y (35). Weaver proporciona además una constante local ≤1,987041505875978 para tramos ordinarios simples positivos, con una cobertura intermedia hasta 2³². Esta nota adapta el traslado y las capas de Weaver. Usamos el mínimo del sufijo completo, una cota logarítmica para las continuaciones de palabras y el cómputo local hasta 393215. La constante 73/40=1,825 mejora la del apéndice B de Weaver en el dominio ordinario común. El récord de alturas sigue interviniendo en la demostración de 4/3 citada. La prioridad fuera de estas comparaciones requiere revisión. [Nikzad, Frinkle y Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1). [Weaver, secciones «Sliding minima» y «Appendix B»](https://rstation.ai/problems/collatz/papers/196/v1).

## Carga en cada posición

Tomemos B=393216=3·2¹⁷. Primero supongamos que las entradas son ≥B. En el tramo no vacío el extremo final es ≥B/2. Una palabra de t pasos, o de ellos impares, actúa por z↦gₜz+cₜ, gₜ=3ᵒ/2ᵗ. Su coste físico en logaritmo natural desde x hasta y es log(y/(gₜx)). Definimos el coste trasladado log((y−2)/(gₜ(x−2))). Ambos costes son aditivos. El físico es el trasladado más Φ(y)−Φ(x), donde Φ(x)=−log(1−2/x). La corrección total es ≤2/(B/2−2), por log(1+v)≤v.

Sea Aᵢ el coste trasladado desde el comienzo hasta i, y Lᵢ=min_{i≤k≤N} Aₖ. Como L_N=A_N y L₀≤A₀, la suma de los incrementos no negativos de L mayoriza el coste trasladado total. Si Lᵢ₊₁−Lᵢ>0, entonces Lᵢ=Aᵢ, y el incremento es a lo sumo Aᵢ₊ₜ−Aᵢ para cada 1≤t≤N−i. Sobre esa palabra ponemos vₜ=2gₜ+cₜ y Dₜ=(vₜ−2)/gₜ. El incremento de A es exactamente log(1+Dₜ/(x−2)), pues y−2=gₜ(x−2+Dₜ). En una entrada par D₁=−2, por lo que ninguna carga positiva empieza allí. En una impar D₁=1. Si caben m pasos y la carga es positiva, D=min_{1≤t≤m}Dₜ cumple 0<D≤1 y la carga es ≤D/(x−2).

Para j=0,…,31 usamos el umbral j/32. D ≤ (1/32)Σⱼ 𝟙{D>j/32}, incluido D=1 y cada punto de la malla. La condición D>j/32 equivale a la supervivencia de todos los iterados virtuales durante m pasos, empezando en 2−j/32, exigiendo valor >2 y usando las ramas v/2 o (3v+1)/2 indicadas por la palabra. Se obtiene restando gₜj/32 al valor virtual que parte de 2.

## Palabras, frontera y cola infinita

Sea m=⌊log₂(x/3)⌋, K=17. Con menos de m pasos disponibles se usa D₁≤1; en cada franja hay a lo sumo m posiciones finales así. También se reserva una entrada impar divisible por 3. Juntas aportan a lo sumo (B/(B−2))(2K+3)/B. En las posiciones restantes 1/(x−2)≤(B/(B−2))/x. La [sección 5 de la prueba de los dos recuentos](PANDAS_SIN_RECORDS.md) demuestra que cada prefijo de m−3 bits con t extensiones admisibles contribuye ≤2⁻ᵐW(t) a la suma de 1/x en una trayectoria fija. Para cada capa se usa la misma tabla W.

Se redondea en la rejilla i·2ᵉ/256≥2 para 256≤i<512, 0≤e≤23; se mata una imagen cruda ≤2. El primer paso par muere en todas las capas; el impar parte de la imagen exacta (7−3j/32)/2. Los demás hijos parten del estado redondeado. Cada nodo cuenta las palabras con sus multiplicidades, nunca las trayectorias de enteros como realizaciones aleatorias.

A partir de un nodo vivo v≥2 el coste H(v)=32 log₂ v cubre la suma de masas vivas de todos los niveles, incluida la raíz. La media sobre los dos hijos crudos menos H(v) es 16 log₂((3+1/v)/4)≤16 log₂(7/8)<−1. Un hijo muerto tiene valor crudo ≥1, y cambiar su coste por cero conserva la desigualdad. La inducción binaria finita seguida de supremo prueba la afirmación. Al primer desborde o al nivel M=384 el valor exacto es <2³², así que H≤1024 para los prefijos congelados aún vivos. Se carga su masa con el peso por palabra completa 7/12 a partir del nivel M. Los desbordes prematuros se mantienen vivos en la cuenta finita; cobrarles todas sus continuaciones al congelarlos domina también lo que les queda más allá de M.

Sean Z_d(s) las multiplicidades acumuladas en las 32 capas a profundidad d (sin dividir por 32) y t(s) el número de extensiones redondeadas de tres bits. Definimos

    U = [Σ_{m=K}^{M−1} 2⁻ᵐ Σ_s Z_{m−3}(s) W(t(s))
         + (7/12)·1024·2⁻ᴹ Σ_s Z_M(s)] / 32.

Por lo anterior, log ρ_alto ≤ 2/(B/2−2) + [B/(B−2)] [(2K+3)/B+U] < 3/8. El verificador suma hacia adelante y hacia atrás con enteros. El valor anterior a la última desigualdad es aproximadamente 0,372430; la comparación en el programa es racional exacta.

## Corte bajo y extremos

Se corta al primer valor <B. Los 393215 inicios inferiores llegan a 1 y el producto máximo de esas primeras llegadas es p=2⁶¹/(3³²·993). Toda cola con entradas >1 es un prefijo de su primera llegada. La [base cotejada por descenso inductivo y pasos acelerados](verificar_residuo_dos.py) prueba ambas afirmaciones directamente. Con t=3/8 y exp(t)≤Σ_{j=0}^6 tʲ/j!+(t⁷/7!)/(1−t/8), la cota global es

    ρ ≤ 7162886104559726362624 / 3928504716476289771255 < 73/40.

En el mapa ordinario, si 1 no es entrada, se agrupa cada paso impar con la división que le sigue. Si falta esa última división se añade y se permite que el nuevo extremo repita un valor. Las entradas abreviadas forman una subsecuencia de entradas ordinarias distintas y el producto no cambia. Si un tramo ordinario simple tiene una salida 1→4, empezar dos o más pasos antes de 1 obligaría a recorrer previamente 4→2→1 y repetir 4. Sólo puede empezar en 1 o en el 2 inmediatamente anterior, y ningún otro impar puede aportar un factor. Su residuo es exactamente 4/3. Se cubren los tramos vacíos.

Como consecuencia adicional, si dos tramos del dominio abreviado llegan al mismo extremo con la misma altura clásica y empiezan en a≤b≤(240/73)a, coinciden sus recuentos: la potencia de seis de la [comparación de Pandas](PANDAS_SIN_RECORDS.md) es mayor que 1/6 y estrictamente menor que 6. La conclusión sigue condicionada a las trayectorias que cumplen esas hipótesis.

Desde la raíz se ejecuta `python3 -B depuracion/revision20261209/verificar_minimos_pandas.py`. El [certificado](verificar_minimos_pandas.py) importa el cómputo de W y de la base. Los [núcleos Lean](PandasBalance.lean) cubren identidad trasladada, incremento positivo del mínimo y margen racional, además de los lemas anteriores. La conexión orbital completa y esta cuenta no se han formalizado en Lean.


## Cinco descensos a la mitad dan 5/3 y cubren las posibles órbitas sin llegada

Con U=3·2²²=12582912, se repite el certificado logarítmico con K=22. Da log ρ_alto<279/1000 para cada tramo con entradas ≥U. Las ramas, la rejilla, las capas y el control infinito permanecen justificados exactamente como arriba. El potencial de borde se evalúa en U/2.

Para cualquier y de [B,U), certificamos una llegada a un valor ≤y/2 con a lo sumo 195 entradas impares. Si el representante mínimo y₀ de una clase módulo 2¹⁶ cumple 2Tᵈ(y₀)≤y₀ para d≤16 y 2·3ᵒ≤2ᵈ, se cubre toda su clase. En efecto, al sumar q·2¹⁶ cambia la imagen por q·2¹⁶⁻ᵈ3ᵒ bajo la misma palabra. Las otras semillas se recorren individualmente hasta el primer descenso a la mitad. Se cubrieron 59726 clases completas y 1080660 semillas individuales, en total 12189696 enteros. Ambos extremos del intervalo se contabilizan con B incluido y U excluido. Otro recorrido por saltos entre impares comprueba los descensos individuales y el censo.

Desde la primera entrada y<U, a lo sumo cinco bloques llevan bajo B pues U=32B. Se detiene el trayecto medio en su primer valor <B incluso si cae dentro de un bloque. Un tramo finito que termine antes sólo utiliza un prefijo de esos bloques. Hasta ese corte cada impar añade a log ρ como máximo 1/(3B). Por ello

    log ρ_(alto y medio) < 279/1000 + 975/(3B).

La misma base exacta de 393215 semillas y el mismo resto geométrico de la exponencial dan ρ≤35675746285695522255189485997969525635625662511316025856977/21520166057246588125325887802880955514880000000000000000000 < 5/3. De nuevo se cubren los tramos ordinarios simples, incluidas sus salidas desde 1. El intervalo de inicios de igual altura y extremo común puede ensancharse a a≤b≤18a/5.

**Corolario para una semilla fija que nunca llegue a 1.** Todo valor <U alcanza 1 por la base y los cinco descensos; la trayectoria de esa semilla se mantiene por encima o en U. Cada prefijo de entradas distintas tiene ρ≤exp(279/1000)<4/3. Si aparece una repetición, se toma el tramo hasta el primer valor repetido como extremo y quedan recogidas todas las entradas distintas de la órbita. Si la órbita es inyectiva, se toma el supremo de los productos crecientes; la misma constante estrictamente menor que 4/3 los acota a todos. No se presupone la existencia de una órbita que evite 1. La demostración deja sin resolver si tales órbitas existen. La cota de 4/3 con cobertura enteramente local queda pendiente para los tramos que entran en la base.

El [certificado de las cinco mitades](verificar_tramo_medio.py) se ejecuta con `python3 -B depuracion/revision20261209/verificar_tramo_medio.py`. El corte de 393216 da por sí solo 73/40 sin esta cobertura intermedia.

## Por dónde atacar el 4/3 en trayectorias que sí entran

La entrada baja coprima con 3 todavía puede llevar un residuo grande. El tramo 668845→1003268→501634→250817 cruza por primera vez bajo B en su último paso y contiene un impar alto. Desde 250817 hasta 1 se cuentan E=88 y O=44, así que su residuo es 2⁸⁸/(3⁴⁴·250817)>5/4. Para esa entrada, el presupuesto del prefijo que dejaría el producto por debajo de 4/3 es (4/3)/ρ(250817), aproximadamente 1,06412. El prefijo exhibido cumple holgadamente el presupuesto. El ejemplo muestra que exigir únicamente coprimalidad y un impar alto apenas reduce la cota necesaria. La siguiente pregunta es cuánto se puede cargar al **prefijo condicionado al valor de entrada**, usando las clases de sus predecesores.
