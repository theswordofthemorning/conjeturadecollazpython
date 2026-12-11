# Vicuñas. Ley límite del número de ramas que superan una ganancia alta

En la raíz Haar ternaria condicionada a G>K, sea M_K el [número de palabras de ganancia estrictamente mayor que K](CUANTAS_RAMAS_SUPERAN_EL_UMBRAL.md). Cuando K→∞, M_K converge en distribución a un entero positivo N. Sus momentos convergen para todo orden menor que dos y positivo. Se tiene E N=1/(2μc) y E N²=∞, con las constantes de la [cola del máximo](COLA_EXACTA_GANANCIA.md). La ley conjunta de (M_K,G/K) también converge. En el límite ambas coordenadas dependen entre sí y el reloj gaussiano del máximo es independiente de la pareja completa. Los primeros bits de ese máximo tienen en el límite la ley Bernoulli(3/4) e independientes de las tres marcas. En particular, esto vale para la raíz ternaria límite cuando se observa en cualquier número fijo de dígitos.

## Una marca que se conserva en una sola rama

Fije v≥1 y una función acotada f de los enteros no negativos, con f(0)=0. A umbral exp x considere

    a(x) = exp(2x) E[f(M_exp(x)) 1_{G>v exp x}].

Para formar a desde los hijos use los umbrales exp(x)/gᵢ donde gᵢ es 1/2 o 3/2 según la rama. Escriba r(x)=a(x)−E_*[a(x−X)] con la ley de pasos inclinada de sesgo 3/4. Para x≥0 la identidad carece de ganancia suficiente. Si sólo una rama tiene palabras de ganancia >exp x, su conteo es el global y la condición suplementaria sobre el máximo coincide en ambos lados. Si ambas están vacías, las contribuciones se anulan. En consecuencia

    |r(x)| ≤ 3 ||f||∞ exp(2x) P(min(A,B)>exp x)    para x≥0,
    |r(x)| ≤ (1+1+1/3) ||f||∞ exp(2x)              para x<0.

Aquí A y B ya incluyen la ganancia del primer paso; B vale cero en la rama ilegal. Por la [integrabilidad de la intersección](COLA_EXACTA_GANANCIA.md#recurrencia-del-máximo), r tiene suma de supremos finita en las celdas enteras. Es Riemann integrable en compactos: por encima de todo umbral positivo hay casi seguramente un número finito de palabras, y los posibles saltos están en el conjunto numerable de ganancias y de sus traslaciones por el factor v. La función a es acotada y tiende a cero a la izquierda. La renovación da

    lim_{K→∞} K² E[f(M_K)1_{G>vK}] = (1/μ)∫ r(x) dx.

Con f=1_{n=m}, m≥1, se obtienen todas las masas con exceso >v. El control de media del [conteo](CUANTAS_RAMAS_SUPERAN_EL_UMBRAL.md) controla uniformemente la probabilidad de conteos grandes; el exceso ya tiende a Pareto(2), sin átomos, por la cola regular. Dividiendo por c se obtiene una única ley de probabilidad conjunta. La cota uniforme de un momento superior a p permite pasar las medias de orden p para 0<p<2. El límite de la media y los dos extremos para la cola se trasladan a N. En particular ln P(N>t)/ln t→−2.

## El segundo momento del límite

Para cada umbral y cada banda diádica B=2ᵏK, Z_{K,B} cuenta las palabras cuya mayor ganancia de prefijo está en (B,2B]. En la [estimación por bandas](CUANTAS_RAMAS_SUPERAN_EL_UMBRAL.md#separar-según-la-máxima-ganancia-de-la-palabra) se demostró K² E Z_{K,B}²≥c₁ para cada k suficientemente grande. Además la misma banda tiene K² E Z_{K,B}³≤Cₖ uniforme en K, siendo k fijo. Elija m bandas con esa cota inferior. La suma de sus conteos truncados individualmente a R/m es ≤min(M_K,R). Por positividad, el cuadrado del último domina la suma de los cuadrados de las truncaciones. Al normalizar por π(G>K) y hacer K→∞, la esperanza de min(M_K,R)² converge a la de min(N,R)². La pérdida de cada cuadrado respecto del momento completo de su banda cuesta Oₖ(m/R), por el tercer momento y la cota inferior de K²π(G>K). Haga R→∞ con esas m bandas fijas: E N²≥c₂m. Puesto que m era arbitrario, E N²=∞. La divergencia del momento antes de pasar al límite, por sí sola, habría sido insuficiente.

## Reloj, exceso y raíz

Añada a la función a la condición de que el máximo tiene longitud j. En la descomposición anterior los hijos desplazan la longitud en uno. A x≥0 sólo hay correcciones cuando las dos ramas exceden el umbral menor. Los valores absolutos de las correcciones de marca j se acotan mediante esa intersección restringida a que la marca de alguna de las dos ramas o del máximo sea j, con sus desplazamientos. Esas longitudes están fijadas por la raíz independientemente de x. Así la suma doble de supremos sobre j y las celdas enteras sigue siendo finita: se usa la cola de la intersección en el extremo izquierdo de cada celda y se suman a lo sumo tres marcas por raíz. A x<0 basta la masa de las mismas marcas multiplicada por exp(2x). La [renovación con fecha](COLA_EXACTA_GANANCIA.md#longitud-del-máximo-y-exceso-sobre-el-umbral) da la misma integral multiplicada por Φ(I) al restringir (L−ln K/μ)/(σ√(ln K)/μ^(3/2)) a I. De ahí la independencia con la pareja límite.

Para ver que N y el exceso V sí dependen, si V_K=G/K>(3/2)^(m−1), la palabra del máximo y sus m−1 prefijos inmediatos superan K. Hay longitud suficiente porque K≥1 y cada paso gana a lo sumo 3/2. Por tanto V>(3/2)^(m−1) implica N≥m casi seguramente, para cada m. Como V tiene cola Pareto positiva a toda altura y N es finito casi seguramente, la independencia de N y V es imposible.

Finalmente, fijado un prefijo inverso w, salvo probabilidad o(K^(−2)) todos los caminos que superan K lo siguen si existe alguno que empiece en w, o ninguno lo sigue. Esto es el [control de solapamientos a profundidad fija](COLA_EXACTA_GANANCIA.md#qué-rama-sigue-una-raíz-de-ganancia-alta). Dentro de ese cilindro la renovación de las dos marcas se aplica a la raíz hija con umbral K/g_w. La normalización total asigna al prefijo su masa 3^(−s)g_w² y deja la misma ley de reloj, conteo y exceso. Al pasar de prefijos a cualquier número fijo de impares se obtiene independencia de la raíz límite respecto de las marcas. La convergencia aquí es distribucional sobre raíces condicionadas.

[Cotejo finito de los conteos y las marcas de máximo](cotejar_cantidad_ramas.py) · [Evidencia](evidencia_cantidad_ramas.txt).
