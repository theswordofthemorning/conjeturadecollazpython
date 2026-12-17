# Ratón, Leonas, Cigarras y Vicuñas · Ritmo de los récords de precio

17 de diciembre de 2026 · C159, B150 y A149 · [Aportes](RECORD_GANANCIA.md) · [Factor de primera marca](FACTOR_MARCAS.md) · [Evidencia](evidencia_ritmo_record.txt)

En la red P,D,R,V bajo M elegir uniformemente un mínimo de componente m con 1<m≤X. Tomar T(x)=x/2 para pares y (3x+1)/2 para impares, prolongado tras 1. Usar el régimen de la [ley de mínimos](MINIMOS_ESCALA.md),

    X→∞,    K=M/X→∞,    K·X^β/(log X)^(3/2)=o(X),    β=H₂(log₃ 2).

Recorrer las flechas activas desde m. Llamar Rₘ(S) al número de precios de flecha ≤S que superan estrictamente a m y a todos los precios anteriores de esa cadena. Usar X≤S≤M. Definir μ=(3/4)ln 3−ln 2 y A∞ como el límite de Aₙ en la [factorización de κ](FACTOR_MARCAS.md), para distinguirlo del conteo de terminales abiertos.

**Para cualquier función b=b(X)→∞ con b≤ln K se cumple**

    sup_{b≤ln(S/X)≤ln K} |Rₘ(S)/ln(S/X) − λ| → 0 en probabilidad,
    λ = A∞/μ,       0,72632975610420 ≤ λ ≤ 0,72632975610430.

En particular, hasta M se tienen (λ+oₚ(1)) ln K récords activos. La longitud en flechas de la cadena es al menos esa cuenta, pues puede incluir precios inferiores a un máximo anterior. La afirmación se refiere a las cadenas a techo finito. No presupone convergencia ordinaria de cada m.

## Comparación de visitas

Por [RegistroCadena](RECORD_GANANCIA.md), si existe marca exterior bajo M, los récords son los de las visitas z=Tʲ(m)≡20 módulo 27 desde j=2, a precio (8z−7)/9, con precio mayor que m y hasta S. Las visitas después del primer exceso sobre M no pueden establecer más récords de precio ≤M. Los j son fechas físicas, dos unidades mayores que las fechas de evento.

Escribir gⱼ=3^rⱼ/2ʲ, con rⱼ el número de impares anteriores a j. Para 0≤i<j, si gⱼ/gᵢ>1, se tiene Tʲ(m)>Tⁱ(m). Para la recíproca basta Tʲ(m)≥4^(j−i). En efecto, sean l=j−i, x=Tⁱ(m), y=Tʲ(m), w=rⱼ−rᵢ. Si 3^w<2ˡ y x≤y, entonces

    2ˡ y < 3^w(x+2ˡ) ≤ (2ˡ−1)(y+2ˡ),

lo que exige y<4ˡ. La igualdad 3^w=2ˡ es imposible. [VentanaRecord](VentanaRecord.lean) prueba la comparación y la condición exacta de récord entre visitas.

## Frecuencia bajo la ley auxiliar

Usar bits independientes bilaterales eᵢ de probabilidad 3/4 de uno. El bit eᵢ corresponde a la paridad en fecha i y se usa para ir de i a i+1. Sea Zⱼ el residuo estacionario módulo 27 generado por

    Zᵢ₊₁ = (3^eᵢ Zᵢ + eᵢ)/2   módulo 27.

Bastan los tres últimos unos estrictamente anteriores a j y los bits intermedios, pues toda composición con tres unos anula el coeficiente inicial. Así la ley estacionaria existe directamente. En un prefijo de paridades de un origen real, tras los tres primeros unos su residuo coincide con Zⱼ sea cual sea ese origen.

Escribir G(i,j)=3^(Σ_{i≤v<j} eᵥ)/2^(j−i). Considerar el indicador Iⱼ de Zⱼ=20 con G(i,j)>1 para toda fecha i<j con Zᵢ=20. Su versión Iⱼ(d) restringe la comparación a j−d≤i<j. Al leer los bits hacia atrás desde j se obtiene exactamente la definición de Aₙ para n=d. Así E*Iⱼ(d)=A_d y E*Iⱼ=A∞. Ambos indicadores son funciones del desplazamiento de una sucesión independiente. Por el teorema ergódico sus promedios convergen casi seguramente a sus respectivas esperanzas, simultáneamente para todos los d enteros positivos.

Comparar con cualquier entero m≥1 que realice el prefijo considerado. Por la ley fuerte, ln gⱼ/j→μ>0. Para j grande, Iⱼ=1 garantiza un récord físico. En efecto, se superan las visitas desde la sincronización por la comparación de ganancias. Las anteriores a ésta quedan superadas también, porque son finitas y gⱼ supera todas sus ganancias. El precio acaba superando m ya que Tʲ(m)≥gⱼm. En sentido inverso, para d fijo y j grande, todo récord físico exige Iⱼ(d)=1. Los residuos de la ventana coinciden y Tʲ(m)≥gⱼm≥4^d.

Estas comparaciones son uniformes en los orígenes compatibles con cada prefijo. Sus fechas iniciales dependen sólo de los bits y de d. Por tanto, al contar desde j=2 hasta j<t, el número de récords de precio mayor que m dividido por t tiende casi seguramente a A∞, uniformemente entre esos orígenes, haciendo d→∞ tras t→∞. Se usan prefijos finitos compatibles en cada longitud, sin requerir que un mismo entero realice la sucesión infinita.

## Transferencia al mínimo uniforme

Poner a=ln K, h=⌊log₂ X⌋+1 y t igual al primer instante con gₜ≥K/4. Bajo la ley auxiliar t/a→1/μ casi seguramente, por la ley fuerte y la cota 3/2 para el factor de un paso. Para la muestra de mínimos, sea J la primera visita física exterior bajo M. El [reloj de los mínimos](RELOJ_MINIMOS.md) da J/a→1/μ en probabilidad y J≤h salvo una fracción despreciable. La positividad de c en esos resultados utiliza la [cota de Weaver, §3, ecuación (4)](https://rstation.ai/problems/collatz/papers/207/v1).

Si J≤h entonces t≤J, porque Tᴶ(m)>M y Tᴶ(m)<g_J(m+2ᴶ) y m+2ᴶ≤3X. Antes de t, todo valor está por debajo de M. Para una familia de prefijos de primera llegada a K/4, de longitud a lo sumo h y probabilidad auxiliar p*, el número de enteros m≤X que los realizan es a lo sumo

    2ʰ·(4/K) p* ≤ 8(X/K) p*.

En efecto los prefijos son disjuntos y la masa auxiliar multiplica por gₜ la uniforme. Se amplía a un período de 2ʰ enteros. Como hay ∼cκX/K mínimos, los sucesos auxiliares de probabilidad o(1) contribuyen o(1) en la muestra. En particular se transfiere t/a→1/μ. Para aplicar las leyes anteriores basta marcar como malo un prefijo detenido si falla la estimación para algún origen compatible o para alguna longitud inicial suficientemente grande entre b dividido por una constante fija y t. La probabilidad auxiliar tiende a cero por la uniformidad casi segura y b→∞. No se condiciona la ley auxiliar a ser mínimo.

## De fechas a logaritmos de precios

Restringir primero a m≥εX con ε>0 fijo. Se omite una fracción asintótica ε² por la ley de mínimos aplicada a ⌊εX⌋. Para j<t≤h se cumple εXgⱼ≤Tʲ(m)<3Xgⱼ. En toda visita z marcada, su precio c=(8z−7)/9 está entre z/2 y z. Así

    ln(c/X) = ln gⱼ + O_ε(1).

Por la ley fuerte transferida, el cociente de la izquierda por j se aproxima a μ uniformemente desde fechas que tienden a infinito y hasta t−1. Para fechas j≤b/(2 ln(3/2)) basta la cota gⱼ≤(3/2)^j, que garantiza precio ≤X exp(b) para b grande. Así no se pierden récords iniciales.

Sea w=ln(S/X)∈[b,a]. Para cualquier 0<η<1/4, con probabilidad tendiente a uno se incluyen todos los récords en j≤(1−η)w/μ, y entre j<t ninguno con j≥(1+η)w/μ, simultáneamente en w. Las fechas del primer grupo son anteriores a t por su ley de escala. El promedio de los indicadores transferido a todas esas longitudes acota la cuenta anterior a t entre (1−η)λw+oₚ(w) y (1+η)λw+oₚ(w), usando el mínimo con t para el extremo superior.

Queda el tramo de t a J. Tiene oₚ(a) fechas, suficiente para w≥a/2. Si w<a/2, ya hay antes de t algún récord de precio >X exp(a/2) con probabilidad tendiente a uno. Basta tomar las fechas entre 3a/(4μ) y 7a/(8μ), donde el número de récords es asintótico en probabilidad a A∞·a/(8μ)>0 y los logaritmos de precio sobre X exceden a/2. Ningún récord posterior puede contribuir a esos w. Hacer η y ε arbitrariamente pequeños prueba la convergencia uniforme.

## Constante

El [control racional](control_ritmo_record.py) coteja el evento Iⱼ(d) por recorrido directo hacia delante hasta d=11 con la recurrencia inversa del factor. En d=1024 usa el error geométrico de aquella ficha. Para cada logaritmo de u=2,3 suma 42 términos de 2Σ z^(2i+1)/(2i+1) con z=(u−1)/(u+1) y acota el resto por 2z^85/(85(1−z²)). Se obtiene 0,09501267416062≤A∞≤0,09501267416064 y la banda indicada para λ. La ley límite es escrita, el encierro es un cálculo entero y racional, y la parte formal local se indica arriba.

El [estudio de las flechas entre récords](BLOQUE_INTERMEDIO.md) separa este ritmo de la longitud de la cadena completa. Hay incluso [flechas sin visita](VENTANA_FLECHA.md).
