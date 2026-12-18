# Ratón y Vicuñas · Cuántos índices entran por un sitio bajo de G59

18 de diciembre de 2026 · [Cifras adicionales](TRITS_EXTRA.md) · [Peso de la fuente](PESO_FUENTE.md) · [Ley de los grupos](LEY_GRUPOS.md)

## 1. El corte en coordenadas de altura y restos

Usamos el atajo positivo T, mitad para el par y (3x+1)/2 para el impar, con continuación tras uno. En [G59(N)](MASA_G59.md), los índices son las fuentes X(i)=x₀+s i con x₀=574085, s=1594323=3¹³, 0≤i<N. La coordenada real de un sitio es su valor dividido por N. En el modelo límite los términos independientes desaparecen de esa coordenada. Los trits, en cambio, conservan el término independiente de cada paso.

Para un destino de trits z∈ℤ₃, tomar las inversiones legales V de largo ≤58 que terminan en una fuente congruente con x₀ módulo s. Para G(V)=3^w/2^d, con w impares en d pasos, poner

    H(z)=máximo de s G(V) sobre esas inversiones,

con cero si no hay ninguna. La admisión del destino a E_N en el modelo es t≤H(z) a altura t>0. Esto vale fuera de las igualdades en el límite por la fórmula afín y el carácter finito de las palabras. Basta conocer z módulo 3⁷¹. Para z múltiplo de tres, H(z)=0. En las unidades,

    c≤H(z)≤C,     c=s/2⁵⁸,     C=s(3/2)⁵⁸.

La primera cota proviene de la [cobertura en 58](../RED_BASE.md), realizada en cualquier entero positivo del resto necesario. Al invertir se divide la posición real por el precio y se actualizan los trits con el paso inverso exacto.

Sea B_t(z) el número de palabras inversas legales de cualquier largo con

* posición de la fuente t/G≤s y trits de fuente iguales a x₀ módulo s,
* todos los sitios de la trayectoria **exceptuado el destino** admitidos por H, incluida la fuente para largo positivo.

Para la vacía se comprueba sólo la condición de fuente, que ya implica admisión. No se exige que el destino mismo esté admitido. La cuenta incluye así tanto un sitio interior como una primera salida. Es finita casi seguramente y está dominada por D_{t/s,∞} de [Cilindros](CILINDROS.md#4-todos-los-largos-y-cualquier-última-letra).

**Resultado local.** Para π de Haar, ρ la densidad de Syracuse y ν₋=ln 2−(ln 3)/2>0,

    t B_t → b ρ    en L¹(π) al bajar t a cero,      b=κ/ν₋.             (1)

κ es la constante de [Masa, §3](MASA_G59.md#3-el-factor-común). Para 1≤p<2 vale también Lᵖ por la cola uniforme de t D_{t/s,∞}. En {M≤a} con a fijo y M el máximo inverso, el paso vale en cada Lᵖ finito por la cota (4) de [Peso](PESO_FUENTE.md#2-una-cota-simultánea-para-densidades-y-poblaciones) y truncación. No se deduce un valor puntual en una raíz entera.

## 2. Contar con bits justos

A la palabra hacia delante U de largo d y peso w se asocia G=3ʷ/2ᵈ, a=t/G, y una coordenada de fuente ζ de Haar. En su cilindro de llegada, ζ es uniforme por inversión. El cambio de π en la raíz a π en la fuente multiplica la masa por 3^(−w). Así la medida con densidad t B_t es suma en d de las leyes de los trits de llegada con **bits justos hacia delante**, trits iniciales ζ independientes y peso

    a · 1_{ζ≡x₀ mod s} · 1_{a≤s} · 1_{trayectoria admitida antes de d}.

En efecto t3^(−w)=a2^(−d). Se cuentan las palabras con su longitud, sin reemplazarlas por una distribución uniforme de sitios alcanzados.

Fijar J≥0. Para d>J, limitar el último test a las fechas de fuente 0,…,J. Con ζᵢ los trits y Gᵢ los precios de esos prefijos, queda, además de la congruencia inicial, una sola condición a≤A_J donde

    A_J=min(s, min_{0≤i≤J} H(ζᵢ)/Gᵢ).

A_J sólo usa esos J bits y un número fijo de trits de la fuente. A d≤J las masas totales son O_J(t). En el límite de la red al sortear un índice uniforme, la altura inicial de X es uniforme en [0,s], sus trits uniformes en x₀ mod s y sus paridades justas independientes de éstos y de la posición a cualquier largo fijo. La masa Haar de la clase es 1/s. Por ello

    E[1_{ζ≡x₀ mod s} A_J] = κ_J,                                      (2)

donde κ_J es la fracción límite de índices que permanecen en E_N hasta J.

## 3. Una renovación con las clases de llegada

Con dígitos justos, el paseo Y_d=−ln G_d tiene deriva ν₋. Para A fijo positivo y x=ln(1/t), la suma en d de los pesos esperados

    E[exp(Y_d−x) 1_{Y_d−x≤ln A}]

tiende a A/ν₋. Se puede fijar un prefijo finito, contando luego con el paseo reiniciado tras él. Se usa la [renovación con fecha](../../revision20261210/COLA_EXACTA_GANANCIA.md) para estos incrementos. Para precisar la aplicación, la suma de celdas de ancho uno en Y_d−x<−D es O(exp(−D)) por la ocupación uniforme de un intervalo. En una ventana compacta de Y_d−x se puede restringir a |d−x/ν₋|≤C′√x con pérdida que tiende a cero cuando C′ crece. La primera entrada antes de esa franja exige una desviación del máximo de las sumas centradas de orden C′√x, y una primera superación tardía se acota con la desviación en la fecha final de la franja. Para controlar revisitas, usar media franja para el primer cruce del borde inferior del compacto, y después la ocupación con cola exponencial del [apartado 2 de Cilindros](CILINDROS.md#2-multiplicidad-del-primer-cruce-ascendente). La cota de segundo momento permite descartar los sucesos de probabilidad pequeña.

En la ventana restante el peso de impares cumple |w−d/2|=O_{C′,D}(√d). A d fijo el teorema local binomial da las densidades normales de las celdas de paso ln 3 con error uniforme o(1/√x). Su fase cambia por ln 2 módulo ln 3 en cada fecha. Partir en intervalos de fecha normalizada y usar la equidistribución de esa rotación irracional da la integral por la inversa de la deriva. La integral de exp(v) sobre v≤ln A es A, incluidos los casos con corte en un átomo de una de las mallas. La aproximación por arriba y abajo con pruebas continuas resuelve el salto. Para A=0 la suma es nula.

Con los datos finitos de ζ y del prefijo fijados, condicionar en d,w en esa misma ventana. La [variante para palabras de largo fijo](TRITS_EXTRA.md#4-palabras-binarias-con-una-restricción-en-el-extremo) asegura que la densidad de trits de llegada es ρ+o(1) en L¹, uniformemente en la ventana. Se puede sustituir por ρ en la suma porque el peso a y la condición a≤A_J ya están determinados y la suma de las masas está acotada. La contribución omitida es pequeña en L¹ por positividad. Sumando sobre los datos iniciales y usando (2), la versión truncada de t B_t converge en L¹ a κ_J ρ/ν₋.

## 4. Quitar la fecha J

Si una trayectoria admitida por el ensayo recortado falla después, para algún i>J anterior al destino se tiene Gᵢ≥c/s. En efecto los trits de la fuente son unidades y cada paso conserva la condición de unidad. Además a≤s. Para cada i, condicionando en los bits hasta i, la suma en d≥i de las esperanzas de a 1_{a≤s} cuesta O(s) uniformemente. Basta el argumento de franjas expuestas en §3 con el nuevo punto de partida, sin tomar límite en él. Por tanto el exceso de masa en L¹ al truncar es a lo sumo

    C₁ s Σ_{i>J} P(Gᵢ≥c/s) ≤ C₂ Σ_{i>J} [(1+√3)/(2√2)]ⁱ.

Se usó Markov en √Gᵢ con bits justos. El límite κ_J→κ da (1).

## 5. Desde un sitio bajo hasta la primera salida

Pasar a la ley P★ **desde la fuente mínima candidata**, con trits ξ iniciales uniformes sin restricción y bits de probabilidad impar 3/4. Sean A={J=∞} del ensayo afín y W el [peso límite](PESO_FUENTE.md). En A el origen es impar y ξᵢ es unidad para i≥1. Para altura inicial t<c/2 escribir

    τ=primera fecha i≥1 con tGᵢ>H(ξᵢ).

Es finita casi seguramente en A por la deriva positiva. Tiende a infinito al bajar t. El componente en el modelo incluye **todas** las fuentes X que terminan en ese valor de salida y que no salieron antes. Su conteo verifica

    t B_{t G_τ}(ξ_τ) → b W    en probabilidad sobre A.                  (3)

Para probarlo, fijar j≥1 y tomar t suficientemente pequeño para τ>j. Al pasar de la fecha i−1 a i con j<i≤τ, el sitio de la fecha i−1 está admitido. La rama que deshace el último paso aporta exactamente el conteo anterior, sin factor. También puede contribuir la fuente vacía y la otra rama si el primer sitio inverso es legal y admitido. Con y′ y b′ para los trits y multiplicador de esa rama, el incremento, multiplicado por t, es no negativo y como máximo

    t + t D_{tGᵢ/(s b′),∞}(y′).

Si no existe la rama se omite el segundo término. Puesto que tGᵢ≤3C/2 hasta la salida, el primer término se paga por 3C/(2Gᵢ). El segundo tiene la forma s b′ Z(y′)/Gᵢ con Z=u D_{u,∞} y u=tGᵢ/(s b′). Ambas contribuciones se suman en L¹ sobre A con cola tendente a cero uniformemente en t por [Peso, §2](PESO_FUENTE.md#2-una-cota-simultánea-para-densidades-y-poblaciones). No se exige independencia entre la fecha de salida y los incrementos.

Para j fijo, t B_{tGⱼ}(ξⱼ) tiende en L¹ a b Wⱼ por (1), pues sólo hay finitísimas palabras hasta j, la ley de ξⱼ en cada una tiene densidad acotada y el factor 1/Gⱼ es fijo en ella. Finalmente hacer j→∞ y usar (2) de Peso. Esto prueba (3). El resultado se aplica al [conteo de mínimos](LEY_GRUPOS.md).
