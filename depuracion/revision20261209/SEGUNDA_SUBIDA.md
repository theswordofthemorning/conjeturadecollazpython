# Vicuñas. Hasta dónde protege una sola división entre dos subidas

Use el atajo T y el mismo visitante 1≤a<m, sin límite de reloj, de la [primera visita tras dividir](UNA_DIVISION.md). Fije t≥2 y H≥1. El candidato cumple 3|m y su palabra empieza por t salidas impares, una par y H impares. La densidad es relativa a esa clase, con t y H fijos al enviar a infinito el límite de enteros. Escribir O para salida impar y E para salida par.

**En una segunda subida de cualquier longitud prescrita**, la densidad que recibe su primera visita en los sitios segundo a último de esa subida es a lo sumo

    7·(4/(3√3))ᵗ.

Para t=32, esos sitios juntos añaden a lo sumo 0,162 puntos porcentuales, aunque H sea de un millón. Las cifras del primer sitio de la [tabla](UNA_DIVISION.md) siguen valiendo al prescribir más bits. Por tanto para t≥32 sobreviven al tramo completo al menos **87,1428 %** en densidad. La cota depende de la longitud de la primera subida. La conclusión se refiere a cada longitud fija de la segunda.

Hay además un coste individual. Sea v=v₃(m). Un alumno que llegue al sitio h de la segunda subida, 1≤h≤H, necesita **al menos v+t+h+1 salidas impares**. Para este coste basta que m tenga la palabra indicada, aunque v=0. A t y H fijos la fracción que admite alguna visita en el tramo completo, condicionada a v≥1 exacto, es sumable en v y tiende a cero.

## Por qué el coste de los sitios posteriores es uniforme en H

Escriba m=2ᵗu−1 y N=(3ᵗu−1)/2. El sitio h es xₕ=(3/2)ʰ(N+1)−1. Si es el primero en recibir visita, la entrada es par. La desigualdad T(x)+1≤(3/2)^(x mod 2)(x+1) exige más de h salidas impares desde a<m<N. Retroceda h tramos hasta un punto impar. Como en la [primera rampa](RAMPAS_SIN_TOPE.md) el índice z≥3 es el entero cuya primera llegada a 1 en la regla 3z−1 tarda exactamente h impares. Si F es la longitud total menos h, el punto intermedio es

    2ᶠ(N+1)−z = D·3ᵗu+w,     D=2^(F−1),   w=D−z,   K=(3/2)ᵗD.

La pendiente necesaria desde un a<m hasta este punto supera K para cualquier palabra fija en el límite. Una igualdad exigiría s=t y largo t−(F−1)<t, que no admite t impares.

Para h≥2 se cumple **0<w<D**. Para h≥3 basta z/2ᶠ≤(3/4)ʰ, demostrado en la ficha de rampas. Para h=2 el primer exponente inverso e₁ es impar y ≥5. De ser 3, el primer padre de referencia tendría magnitud 3 y no admitiría otro tramo. El cálculo explícito da

    z/2ᶠ=(4/9)(1+2^(−e₁)+3·2^(−e₁−e₂)) ≤ 23/48 < 1/2.

Ésta es la diferencia que permite usar un **entero positivo** w para toda primera visita tardía en la segunda subida. El punto intermedio coincide con w en t dígitos ternarios. Si una palabra cruzara K con a lo sumo t impares, se podría aplicar en w. Su padre Z es un entero positivo, de modo que la ganancia G≤w/Z≤w<K. La positividad vale para cada padre impar legal de un entero positivo. Las duplicaciones por sí solas disminuyen la ganancia.

Para cruzar hay entonces que gastar primero t tramos impares desde w. Sea Jₜ(w) la suma del cuadrado de sus ganancias. Cada padre impar Z aparece a lo sumo una vez para ese número de tramos, porque su órbita directa es única y cada retorno al mismo valor exige otra salida impar. Así Jₜ(w)≤w²Σ₍Z impar₎Z⁻²≤(5/4)w². La última cota usa (2i+1)⁻²≤1/(4i(i+1)) para i≥1. En el punto intermedio, 3|m fija además un dígito ternario. Tras los primeros t tramos quedan todos los dígitos posteriores libres salvo ese dígito, lo que cuesta a lo sumo un factor tres en la cota de cruce. La masa por índice z queda así acotada por

    3 Jₜ(w)/K² ≤ (15/4)(4/9)ᵗ.

Otro mayorante consiste en olvidar los t+1 dígitos fijados desde el principio, con coste a lo sumo 3^(t+1). La [cota cuadrática](ANTEPASADOS_POR_FACTOR.md) da entonces 3^(t+1)/K² ≤ 12·(4/3)ᵗ(9/16)ʰ/z². Cada z codifica un único h. Sean Z₀=⌈3^(t/2)⌉ y β=4/(3√3). Hay a lo sumo Z₀/2 impares ≥3 hasta Z₀ y la suma de z⁻² por encima es ≤1/Z₀. Aplicando el primer mayorante por debajo y el segundo por encima queda

    (15/8)Z₀(4/9)ᵗ + 12(9/16)²(4/3)ᵗ/Z₀ < 7βᵗ.

Se usó 3^(t/2)≤Z₀≤(4/3)3^(t/2). La misma suma domina cualquier intervalo de h≥2. La transferencia a enteros y reloj ilimitado sigue de la cota de llegadas tardías para cada plazo fijo del candidato. La identidad de cada clase finita es independiente de los bits binarios adicionales que prescriben H.

## Cuántos impares necesita cualquier visitante

Ponga s=t+h, j=s+1. La palabra de m hasta xₕ tiene aditivo B₀ en 2ʲxₕ=3ˢm+B₀, donde B₀=3ˢ+2ᵗ(3ʰ−2^(h+1)). Considere primero un alumno que entra por el par 2xₕ. Como xₕ≡2 mod 3, antes debió visitar 4xₕ. Ambos superan a m. La desigualdad de crecimiento impide llegar a 4xₕ en j−2 pasos o menos, pues 4xₕ+1≥3(3/2)^(j−2)(m+1). Se puede entonces cortar la trayectoria j pasos antes de su llegada.

Llame U a esos últimos j bits. Sus dos últimos son pares. Por ello su número q de impares es ≤j−2 y su aditivo Bᵤ está entre 0 y 3^(j−2)−2^(j−2), el máximo de una palabra de j−2 bits. Al restar las fórmulas afines, el punto del corte es 3ᵏm+w con k=s−q≥1 y w=(B₀−Bᵤ)/3ᑫ entero. Se cumple 0<w<2·3ᵏ. Para h=1, B₀=3ˢ−2ᵗ supera el máximo de Bᵤ. Para h≥2, B₀>3ˢ. El techo B₀<2·3ˢ vale para todos los h.

El [lema certificado en Lean](VicunasSegundaSubida.lean) dice que llegar a 3ᵏm+w desde a<m exige más de v+k impares bajo esas dos desigualdades sobre w. Para verlo, suponga que la palabra hasta el corte tiene largo l y r≤v+k impares. Si m=3ᵛu₀, el [techo y la traslación binaria](VicunasCorte.lean) dan un entero z≥1 tal que

    a=z+2ˡ3^(v+k−r)u₀,     Tˡz=w,     Sₗ(z)=r.

De a<m sale 2ˡ3ᵏ<3ʳ. La fórmula afín da 3ʳz≤2ˡw, de donde z<w/3ᵏ<2. Pero z=1 sólo visita 1 y 2, y con esos destinos su ganancia es ≤2. La desigualdad anterior exige ganancia >3ᵏ≥3. Por tanto r≥v+k+1. Sumando los q impares finales se obtienen al menos v+s+1.

Si el alumno entra por impar pasó por el sitio anterior y añade un impar a su coste. Para h=1 el predecesor es N, cuyo único padre es la cima de la primera rampa. Allí vale el [presupuesto certificado de la rampa inicial](VicunasMenores.lean). Inducción en h cubre todas las entradas. El tratamiento del sufijo U y la inducción tienen prueba escrita. Lean comprueba el lema general del punto de corte.

## Qué pasa al fijar cada vez más factores de tres

Para una entrada nueva por un U fijo, los primeros v+k tramos inversos hasta el punto de corte son legales desde la misma raíz entera w, pues 3ᵛ divide a m. El presupuesto recién demostrado garantiza que esos tramos existen. En cualquier palabra de visita de largo fijo, hasta el corte hace falta ganancia >3ᵏ para m suficientemente grande. Una igualdad es imposible ya que k≥1. Después de fijar el prefijo, los dígitos ternarios libres son uniformes salvo la condición de unidad en m/3ᵛ, que cuesta a lo sumo 3/2. De la cota del primer cruce sigue una contribución ≤(3/2) J_(v+k)(w)/3^(2k). Si la ganancia del prefijo ya superaba el umbral, este mayorante por prefijo es al menos uno.

Para cada w>0 se tiene ΣᵣJᵣ(w)<∞ por [la suma en una raíz positiva](VISITAS_POR_VALORACION.md). Para t,H fijos sólo hay finitos U y sitios. Sumando con las visitas ya cubiertas en la primera rampa se obtiene la sumabilidad anunciada. Este argumento usa la identidad de la raíz positiva, desarrollada también en [Lean Assurance Lab, §5](https://rstation.ai/problems/collatz/papers/229/v1). El valor externo de Θ∞ y la ley del mínimo orbital no intervienen en estos resultados.

Como consecuencia, entre los impares de valoración ternaria exacta v que comienzan con t≥4 impares, la fracción que recibe por primera vez una visita exactamente en t+2 **tiende a la mitad** cuando v crece. Una mitad de las extensiones binarias divide por segunda vez y casi todas reciben allí su primera visita. En la otra mitad, la que vuelve a subir, la fracción visitada tiende a cero. Los pesos de cada t son geométricos, independientes de v por el teorema chino, con cola uniforme. Entre todos los impares de valoración v, pedir además t≥4 y ese primer encuentro en t+2 da un límite de 1/16.

[Cotejo sobre órbitas enteras, salidas y axiomas de Lean](evidencia_una_division.txt).
