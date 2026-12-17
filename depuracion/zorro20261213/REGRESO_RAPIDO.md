# Ratón, Leonas, Cigarras y Vicuñas · Orden exacto de los regresos rápidos

17 de diciembre de 2026 · C140, B131 y A130 · [Regreso a un nivel bajo](REGRESO_MARCAS.md) · [Altura](ALTURA_MARCAS.md) · [Evidencia](evidencia_regreso_rapido.txt)

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. Para X entero, h=⌊log₂ X⌋, M=⌊X^(1+λ)⌋ e Y=⌊a X^q h^s⌋ contar Wₕ índices distintos z=27n+20, 8z>9M+7, vistos como **primera marca** desde algún x≤X entre las fechas 2 y h, con regreso posterior a un valor ≤Y hasta la fecha h inclusive. Cada índice se cuenta una vez, aunque tenga varios orígenes.

Fijar λ>0, 0<q≤1, a>0 y s real, con Y≤X para X grande. Poner p=log₃ 2, γ=log₂(3/2), η=(3/4)log₂ 3−1, d=1−(1/2)log₂ 3 y b=1+λ−q. Se trata el régimen

    λ/γ < 1−b,      λ/η + b/d > 1.

La primera condición deja tiempo para subir y bajar. La segunda sitúa el plazo por debajo del centro de la [ley conjunta](REGRESO_MARCAS.md). Usar entropía binaria H y definir en λ/γ≤t≤1−b

    u(t)=p(1+λ/t),       v(t)=p(1−b/(1−t)),
    G(t)=t H(u(t))+(1−t)H(v(t)),     F=máx G(t).

Sean t₀ el punto de máximo, u=u(t₀), v=v(t₀), θ=log₃((1−v)/v). Entonces

    Wₕ = Θ_{λ,q}(a^θ X^F h^(sθ−1/2)).

Las constantes implícitas se pueden elegir independientes de a y s fijos, aunque el inicio del régimen dependa de ellos. La prueba de orden es escrita. La separación y varias desigualdades enteras se verifican en Lean.

## Las dos inclinaciones

Con C(w)=−p log₂ w−(1−p)log₂(1−w) se tiene G′(t)=C(u(t))−C(v(t)). La primera contribución decrece estrictamente desde infinito y la segunda crece estrictamente hasta infinito, porque u baja hacia p y v se aleja de p hacia cero. Por tanto t₀ es interior y único.

Se cumple C(3/4)=C(1/2)=1. Para tener u≤3/4 se necesitaría t₀≥λ/η y, por igualdad de C, también v≥1/2, es decir 1−t₀≥b/d. Esto contradice el régimen. Así u>3/4 y v<1/2. Con α=log₃(u/(1−u))>1 y θ>0, las dos normalizaciones coinciden,

    L=(1+3^α)/(2·2^α)=(1+3^(−θ))/(2·2^(−θ))>1.

En efecto, su logaritmo binario vale C(u)−1=C(v)−1. Al desarrollar las entropías se obtiene

    F=1+log₂ L−αλ−θb.

## Cota superior sin sumar dos pérdidas de raíz

Si hay visita en j y regreso en k pasos más, j+k≤h, las ganancias g=3^r/2ʲ y g'=3^l/2ᵏ de los dos bloques satisfacen

    g>D=M/(2X),    g'≤E=Y/M.

Lo certifica [RegresoRapido](RegresoRapido.lean) mediante las dos cotas afines. En particular k≥log₂(M/Y)≥bh/2 para X grande. Ampliar los orígenes a dos períodos de longitud 2ʰ. Las dos palabras directas en posiciones disjuntas tienen bits justos independientes en este conteo.

Cambiar en el primer bloque a bits de probabilidad u de uno y en el segundo a v. La masa justa se obtiene multiplicando por L^(j+k) g^(−α)(g')^θ. Denotar por Uⱼ y Vₖ las esperanzas bajo las nuevas leyes de

    (D/g)^α 1_{g>D},       (g'/E)^θ 1_{g'≤E}.

Se tiene Vₖ=O(1/√h) por la masa binomial puntual máxima y una serie de razón 3^(−θ) en los pesos decrecientes. Además Σⱼ Uⱼ=O(1), uniformemente en D. Para verlo agrupar ln(g/D)>0 en intervalos unitarios. El número esperado de visitas a cualquier intervalo de longitud uno es acotado. Tras la primera visita, volver m pasos después exige un incremento logarítmico a lo sumo uno. La probabilidad es ≤exp(1/2)ρ^m con ρ=Eᵤ g₁^(−1/2)<1 porque u>3/4. Se suma en m y luego en los intervalos con el factor exp(−αl) del intervalo que empieza en l.

Para j fijo, Σ L^(j+k−h) sobre k≤h−j está acotada por L/(L−1). Resulta

    Wₕ = O(X L^h D^(−α) E^θ / √h),

que da la cota superior por la identidad de F. Esta cota abarca todas las fechas posibles y todos los niveles de la marca.

## Hacer que la marca determine el corte

Para cada entero i múltiplo de ocho con |i−t₀h|≤√h poner k=h−3−i. Construir las primeras h−1 paridades desde x en [2^(h−1),2ʰ). Se realiza una vez cada palabra.

1. Tomar el [ascenso inyectivo](ALTURA_MARCAS.md) de longitud i y peso r=⌈log₃(8·2ⁱM/X)⌉. Su primer bloque de i−12 pasos tiene 36 unos en cada extremo y al menos dos tercios de unos en cada prefijo y sufijo. Le siguen doce unos. Hay al menos binom(i−84,r−84)/2 opciones, pues r/i→u>3/4.
2. Añadir 01. En la fecha i ocurre el primer evento y=Tⁱ(x)=36n+26 entre 2M y 48M, y en i+2 se llega a z=27n+20 entre M y 37M.
3. Elegir los k bits restantes con peso l=⌊log₃(2ᵏY/(64M))⌋. Fijar los ocho últimos en cero. En los k−8 anteriores exigir en cada sufijo a lo sumo la mitad de unos. Como l/k→v<1/2, una fracción positiva uniforme de las palabras de peso l cumple ambas condiciones. En efecto, tras reservar los ocho ceros, por reflexión en el primer exceso de unos leyendo al revés sirven exactamente binom(k−8,l)−binom(k−8,l−1). La razón de esta diferencia a binom(k,l) tiende a (1−v)^8(1−2v)/(1−v)>0.

Para gₖ=3^l/2ᵏ se tiene Y/(192M)<gₖ≤Y/(64M). Entonces Tᵏ(z)<gₖ(z+2ᵏ)<Y. Para cada j≤k−8 el multiplicador de los últimos k−j pasos es a lo sumo 1/256 por los ocho ceros y la condición de sufijos. Por tanto

    Tʲ(z) ≥ gⱼ z ≥ 256 gₖ z > Y.

El primer regreso desde z está en (k−8,k]. **Distintos cortes i dan intervalos disjuntos**, luego no comparten marca. Para el mismo i, la marca determina y, el peso r está fijado y x≡15 módulo 16. La corrección uniforme menor que nueve obliga a que el origen sea único. [RegresoRapido](RegresoRapido.lean) verifica el cálculo de los sufijos, la franja y la separación entre y dentro de los cortes.

## Sumar los cortes

A cada i corresponden al menos una constante por binom(i,r)binom(k,l) marcas. Las constantes son uniformes en la ventana porque u y v son interiores. Por Stirling el producto es comparable a

    2^[i H(r/i)+k H(l/k)] / h.

Para t=i/h, el exponente es hG(t)+θ(log₂ a+s log₂ h)+O(1). En efecto los tres pasos reservados y el redondeo de los pesos cuestan O(1). El desplazamiento en l es p(log₂ a+s log₂ h) más un error acotado, y pH′(v)=θ. Sustituir v(t) por v en esa derivada cuesta O((|log a|+|s|log h)/√h), y el resto cuadrático es O((1+|log a|+|s|log h)²/h). Ambos son o(1) para cada a,s fijos. Finalmente hG(t)=hF+O(1) por G′(t₀)=0 y segunda derivada acotada cerca de t₀.

Hay Θ(√h) enteros elegidos. Por inyectividad se suman todas las cuentas y se obtiene la cota inferior anunciada.

## Controles

    python3 -B control_regreso_rapido.py --cortas 1 4 9 12 16 18 --anchos 1024 2048 4096 --milesimas 120 899 390 --centros 8

El [control](control_regreso_rapido.py) compara las órbitas cortas con los dos pesos necesarios. Para X=2^18, M=2^20, Y=2^16 hay 424 orígenes y 262 índices. En los anchos largos se prueban 9, 12 y 17 cortes separados por ocho fechas con ocho centros por corte. Se verifican la primera marca, la franja de regreso y la ausencia de colisiones en cada ensayo. Los exponentes de M e Y en el control son diádicos redondeados.
