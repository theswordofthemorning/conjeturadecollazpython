# Vicuñas. La escala del grupo visitante más lejano

Sea m=8ᵇu−5, con u recorriendo los enteros positivos. Para 3≤e≤3b considérese el menor m+5−2ᵉ, omitiendo los finitos casos en que no sea positivo. El grupo e comprende todos los orígenes que, tras la rampa de 3b pasos, comparten sitio y cuenta de impares con ese menor. Sea Vᵦ el conjunto de exponentes cuyos grupos visitan algún sitio anterior al primer descenso del candidato. El visitante dispone de cualquier reloj. Todas las probabilidades son densidades naturales en u con b fijo. Existen C,c absolutos tales que, para b≥3 y R≥1,

    P(existe e en Vᵦ con |e−b|≥R√b) ≤ C exp(−cR²).

En particular, si Kᵦ/√b→∞, con densidad tendente a uno **todos los grupos visitantes** cumplen |e−b|<Kᵦ. Para la inclusión contraria, la [cota conjunta del centro](EXPONENTES_VISITANTES.md) asegura que todos los grupos de |e−b|≤ε√b visitan con probabilidad ≥1−Cε−O(1/√b). Así, fijada cualquier tolerancia η>0, se pueden elegir 0<r<R finitos para que, para todo b suficientemente grande, con probabilidad ≥1−η,

    {e: |e−b|≤r√b} ⊆ Vᵦ ⊆ {e: |e−b|<R√b}.

La inclusión exterior simultánea mejora la que se obtenía al sumar las cotas individuales, que exigía una franja de orden √(b ln b). Se mide la distancia entre exponentes; la distancia física del representante es 2ᵉ−5.

## Cuántas trayectorias quedan por vigilar en cada fecha

En el corte t=3b los sitios son Yₑ=3^(3b−e)u−1 con pesos 3b−e. Para todo horizonte s posterior al corte, sea qₛ la probabilidad de que dos **grupos contiguos** difieran en sitio o peso al cabo de s pasos. Por la identidad (y,3y+2) de los grupos vecinos, qₛ es la probabilidad de supervivencia en s+1 pasos de dos enteros adyacentes condicionando el primero a ser par. Por ello qₛ≤2p(s+1)≤C/√(s+1), donde p es la [cola de Cigarras](CIGARRAS_ORDEN_DE_LA_COLA.md). La ley de cada arista es la misma.

Ordene un intervalo I de N exponentes consecutivos y divídalo en tramos máximos de grupos contiguos que en s tienen el mismo sitio y el mismo peso. El número de tramos es uno más el número de aristas sin fusión. Por linealidad de esperanza,

    E[número de tramos en s]=1+(N−1)qₛ.

Elija el extremo izquierdo de cada tramo como representante. La selección depende sólo del residuo de u módulo 2ˢ, pues en una pareja con pesos iguales se cancelan las pendientes al comparar los sitios. Después del corte, cada sitio individual tiene coeficiente impar sobre u. Tras una palabra de s pasos, el coeficiente de la imagen sobre la prolongación libre de ese residuo sigue siendo impar. Por tanto, condicionado a esa clase y al conjunto seleccionado, la cuenta de impares de cada representante en los s pasos siguientes es binomial (s,1/2). Todos los miembros de su tramo tienen idéntica cuenta adicional. Es posible que dos tramos separados compartan sitio y peso; contarlos por separado conserva la cota.

## Máxima desviación de una familia en un intervalo de exponentes

Sea P una potencia de dos, con N≤√P+1. Escriba Bₑ(P) para los impares adicionales del grupo e en esos P pasos. Para x≥1 se cumple

    P(max_{e en I} |Bₑ(P)−P/2| > x√P) ≤ C exp(−c x²).

Separemos el primer paso y los intervalos [s,2s), con s=P·2^(−j) para j=1,…,log₂P. La primera desviación absoluta es 1/2. Para el j-ésimo intervalo, condicionado al residuo en s, basta aplicar Hoeffding a los representantes. Integrando su número esperado, la probabilidad de que alguno de los grupos exceda una desviación absoluta a allí es ≤2C·2^(j/2)exp(−2a²/s). Use aⱼ=γ x√P·2^(−j/3), con γ=(2^(1/3)−1)/2. Como Σaⱼ≤x√P/2, un exceso total requiere un exceso en algún intervalo. La suma de probabilidades está acotada por

    C Σ_{j≥1} 2^(j/2) exp(−2γ² x²·2^(j/3)) ≤ C′ exp(−γ² x²).

La última serie converge, pues para x≥1 y v≥1 se tiene 2x²v≥x²+v. Para P=1 la desigualdad es inmediata. La suma usa independencia temporal de los bits de cada representante dentro de su propia clase, sin imponer independencia entre representantes.

## Aplicación antes del descenso

Tómese P la primera potencia de dos ≥2b, así 2b≤P<4b. El [control del descenso](CUENCAS_Y_VECINOS.md) da P(D>3b+2b)≤exp(−9b/400) en densidad. A b fijo se eliminan además las visitas no equilibradas de todos los grupos: hay finitos orígenes relevantes, cada uno con la [cota para relojes tardíos](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso). Si hubo visita equilibrada antes del descenso y D≤3b+2b, en 3b+P sigue habiendo coincidencia de sitio y peso. Por tanto

    |e−b| = |Bₑ(P)−B_candidato(P)|.

Para cada j≥1, los exponentes con j√b≤|e−b|<(j+1)√b están en dos intervalos de longitud ≤√P+1. La igualdad exige una desviación respecto a P/2 de al menos j√b/2 en la cuenta del candidato o en algún grupo de uno de esos intervalos. La primera cuenta es binomial y para los grupos rige la cota maximal. Como √P<2√b, la probabilidad para cada franja es ≤C exp(−c j²), ajustando C para los primeros j y para el extremo no estricto. La suma desde ⌊R⌋ tiene el mismo tipo de cota. Si R≤2√b el término de descenso tardío también es ≤exp(−9R²/1600). Para R>2√b no hay exponente en el rango solicitado. Esto cierra el enunciado.

En particular, el máximo de |e−b| entre visitantes (cero si el conjunto es vacío) tiene todos los momentos de orden a>0 comparables a b^(a/2). La cota superior se obtiene integrando la cola, y la inferior usando la inclusión interior con, por ejemplo, tolerancia 1/2. El número de exponentes visitantes tiene los mismos órdenes para sus momentos, por la inclusión interior y porque nunca excede el doble del radio exterior más uno. Estas comparaciones conciernen a grupos, no al número de semillas individuales que contiene cada grupo.

[Verificador por las órbitas positivas y las clases binarias](cotejar_radio_exponentes.py) · [Evidencia](evidencia_radio_exponentes.txt). La cota maximal, las inclusiones en probabilidad y los momentos tienen prueba escrita. Las identidades de grupos contiguos y el paseo auxiliar tienen [lemas Lean](CigarrasOrdenCola.lean). El [llenado del interior](INTERVALO_DE_VISITANTES.md) y la [posición del centro](POSICION_EN_EL_INTERVALO.md) reducen la distribución crítica a la de la anchura.
