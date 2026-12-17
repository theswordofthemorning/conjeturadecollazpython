# Ratón, Leonas, Cigarras y Vicuñas · El presupuesto lineal y el factor de raíz cuadrada

17 de diciembre de 2026 · C248, B239 y A238 · [Umbral](UMBRAL_VISITANTE.md) · [Tres grupos](TRES_RAMAS.md) · [Vicuñas](../revision20261210/MAXIMO_INVERSO_POR_RESIDUO.md) · [Lean](SufijoVisitante.lean)

**En la población de A237, permitir al visitante hasta r+1 pasos impares conserva el exponente del presupuesto cero.** Para cualquier presupuesto intermedio, incluso variable sin límite relativo, se obtiene uniformemente

    Nₕ(bₕ) = Θ_D(2^(E₀h)/√h),      E₀ ≈ 0,9166387102.

La estimación da cotas por constantes positivas. No identifica una constante asintótica única. Se refiere a la ausencia de certificados en los plazos indicados. La separación permanente queda abierta.

## Dominio del resultado

En los enteros positivos T divide el par por dos y transforma el impar x en (3x+1)/2, continuando tras el 1. Los relojes son independientes, desde cero. El peso wᵢ(x) cuenta las entradas impares en los primeros i pasos. Usamos exactamente la [población de A237](UMBRAL_VISITANTE.md#qué-se-cuenta). Para h=5n,

    s=⌈2h/125⌉,    H=⌊122(h+5)/125⌋+1,    r=⌊3(h+5)/200⌋+1,
    16·2ʰ≤24t+19<32·2ʰ,    3^(r+4)∣t,
    z=9t+8=2ˢv,    v impar,    X=3ˢv−1,    2³⁰∣X+2.

Sea uᵢ=9i+7, yᵢ=81i+64. Para 0≤d≤s−7 poner m=3ᵈz/2^(d+7), K_d=64m−1 y L_d=384m−2. Contamos t que cumplen simultáneamente

1. No hay encuentro directo en el par (uₜ,yₜ) hasta H ni en los pares de K_d hasta H−d−1, para todos los d admisibles.
2. Para d=D,…,D+7, D≥0 fijo, los [tres grupos de sitios](TRES_RAMAS.md#variables-y-fechas) son disjuntos hasta W=⌊0,038h⌋.
3. Desde un extremo uᵢ o yᵢ con i<K₀ en [R de A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo) no se alcanza ningún Tᵏ(u_{K₀}) con k≤H−1 usando ≤bₕ impares. La fecha del visitante es libre.

El resultado vale para todo 0≤bₕ≤r+1 entero. También vale si sólo se exige la condición 3. Poner

    L=log₂3,     p=(976/L−16)/960,     q=1−p,
    H₂(p)=−p log₂p−q log₂q,     E₀=(24−15L+960 H₂(p))/1000.

En esta nota q denota la probabilidad de par. Por [las cotas enteras previas](UMBRAL_VISITANTE.md#a237--cuándo-coinciden-los-exponentes), 0,624<p<5/8<1/L. La cuenta de la condición 3 sola con bₕ=0 dará la cota superior. Las tres juntas con bₕ=r+1 darán la inferior.

## C248 · El sufijo real limita la multiplicidad

Para un blanco positivo x y presupuesto entero b≥0, sea M_b(x) el máximo de 3ʲ/2ˡ sobre todas las llegadas Tˡ(a)=x con j≤b impares. Existe porque se incluye el camino vacío y toda mejora tiene l≤bL. La letra l representa la longitud del competidor. Sea k la longitud de otro camino al mismo blanco con **el mismo peso j**. Cuando se menciona una palabra binaria se lee en dirección de T, con uno para impar.

Para esa palabra de k pasos desde y, con impares en posiciones 0≤i₁<⋯<iⱼ<k, el aditivo es

    2ᵏx = 3ʲ y + B,      B = ∑_{a=1}^j 3^(j−a) 2^(iₐ).

Es la [fórmula de Vicuñas](../revision20261210/MAXIMO_INVERSO_POR_RESIDUO.md). Con longitud y peso fijados, B identifica la palabra. Su paridad detecta el primer bit porque la contribución de esa posición, si es impar, es 3^(j−1) y las demás son pares. Quitar la contribución, dividir por dos y repetir.

Supóngase que el competidor alcanza el máximo M_b(x)=3ʲ/2ˡ. Se tiene k≥l. Cada sufijo de la palabra de k pasos es también una llegada legal a x con a lo sumo b impares. Luego

    3B/2ᵏ = ∑_{a=1}^j 3^(j−a+1)/2^(k−iₐ) ≤ j·3ʲ/2ˡ.

Fijar el competidor determina x módulo 3ʲ por su propio aditivo, pues 2 es invertible módulo 3ʲ. Al fijar también k queda determinado B módulo 3ʲ, incluso si el blanco entero varía. En efecto, si A es el aditivo del competidor, entonces B≡2^(k−l)A mod 3ʲ. Basta así guardar el código ⌊B/3ʲ⌋, que satisface

    0 ≤ 3⌊B/3ʲ⌋ ≤ j·2^(k−l).

En consecuencia hay **a lo sumo 1+⌊j·2^(k−l)/3⌋** palabras reales por competidor y longitud k. Se usa que los sufijos propios del camino observado están acotados por ese máximo. Usar un competidor arbitrario de ganancia grande en vez de un máximo dejaría esta justificación incompleta. [SufijoVisitante.fibra](SufijoVisitante.lean) construye la codificación inyectiva en el intervalo de enteros indicado a partir de las dos ecuaciones afines y la cota de ganancia de los sufijos.

## B239 · Una cola para blancos elegidos por la propia trayectoria

Tomar una ventana de n bits de paridad independientes de T con probabilidad p de impar, ahora para cualquier 1/2<p≤5/8. Cada palabra admite representantes positivos por la biyección de paridades. El representante puede depender de la palabra. Sea x el sitio al final. Para todo b entero no negativo y U>1,

    Pr(la ventana tiene ≥b impares y M_b(x)≥U) ≤ C_p U^(−1/32).

La cota es para la intersección, sin dividir por la probabilidad de tener suficientes impares. No se exige uniformidad de x en ninguna progresión ternaria.

**Prueba.** En el suceso considerado elegir una palabra maximizadora de peso j≤b y longitud l. Como U>1 se tiene j≥1. Mirando la ventana desde el final, detenerse al encontrar el j-ésimo impar. Se obtiene un sufijo real de longitud k con j impares. Existe gracias a la condición sobre b. El resto de la ventana queda libre. Por C248, para un competidor fijado, sumando incluso longitudes que excedan la ventana, la masa queda acotada por

    ∑_{d≥0} (1+j·2ᵈ/3) pʲ q^(l+d−j)
      ≤ (1+j)/(1−2q) · pʲ q^(l−j),       d=k−l.

Esto cuenta una unión de cilindros. No presupone independencia entre el competidor y el sufijo. A longitud l hay a lo sumo binom(l,j) competidores. La restricción 3ʲ/2ˡ≥U permite multiplicar cada término por (3ʲ/2ˡ)^a U^(−a)≥1 con a=1/32. Para l fijo se suma en j por el binomio, mayorando 1+j por 1+l. Al sumar después en l≥0 se obtiene la cota con

    λ=(p·3^a+q)/2^a,      C_p=1/((1−2q)(1−λ)²).

En efecto λ<1 porque 3^(1/32)<1,03494, 2^(1/32)>1,02189 y p≤5/8. [Comparaciones exactas](evidencia_lean_sufijo_visitante.txt). En particular la constante es independiente de la longitud y del presupuesto. Una ventana sin b impares se tratará aparte.

## A238 · El mismo orden en los dos extremos del presupuesto

### Cota superior

Escribir M=H−s−30 para la longitud libre. Se distingue de la ganancia M_b que lleva subíndice. Por [C247](UMBRAL_VISITANTE.md#c247--un-techo-impuesto-por-seis-mitades), aun con bₕ=0 la tercera condición exige w_H(uₜ)≥H/L−O(1). El peso de la palabra libre es entonces ≥pM−O(1), pues los primeros s+30 pasos tienen s+29 impares y H/L−s−29=pM+O(1).

Como p>1/2, el cociente binom(M,j+1)/binom(M,j)=(M−j)/(j+1) queda uniformemente por debajo de uno en esa cola para h grande. Por la fórmula de Stirling, un peso pM+O(1) aporta Θ(2^(M H₂(p))/√M) palabras. La suma de la cola satisface la misma cota superior.

Cada palabra fija una clase de t módulo 2ᴴ por el [levantamiento de paridades](VISITA_SIETE.md#palabras-con-representantes-reales). En el intervalo indicado, al imponer el módulo ternario, le corresponden

    Aₕ + O(1) representantes,    Aₕ=(2/3)·2^(h−H)·3^(−r−4).

Se tiene Aₕ=2^((0,024−0,015L)h+O(1)) con exponente positivo porque L<1,585. Multiplicando por las palabras se obtiene la cota superior anunciada.

### Una capa de peso fijo

Fijar un entero C>0, suficientemente grande pero **independiente de h**. Usar la ley de Bernoulli de parámetro p de esta nota sobre los M bits libres y condicionar a peso total libre

    mₕ=⌈H/L⌉−s−29+C = pM+O_C(1).

Dentro de esta capa todas las palabras tienen la misma masa. El sitio final de la izquierda tiene ganancia logarítmica en base dos de al menos LC respecto de uₜ. Recogeremos una fracción positiva de la capa, lo que conserva el divisor √h.

Hay dos reglas de cambio de ley. Para cualquier evento se puede multiplicar la probabilidad sin condicionar por O(√M), pues la capa tiene masa Θ(1/√M). Para un evento que dependa de un conjunto fijo de k≤M/2 posiciones, basta multiplicar por 3/2 para todo h suficientemente grande, una vez fijado C. En efecto, por independencia el cociente está acotado por

    max_j Pr(Bin(M−k,p)=j) / Pr(Bin(M,p)=mₕ)
       ≤ (1+o(1))√(M/(M−k)).

La estimación es uniforme en k≤M/2. El máximo se obtiene a distancia ≤1 de la media y Stirling da (1+o(1))/√(2πnpq) tanto allí como para cualquier desplazamiento acotado de la media de Bin(n,p). El límite superior √2 es menor que 3/2. Los conjuntos de posiciones que se utilizan abajo se eligen antes de ver los bits.

### Que no entren visitantes

Se toma b=r+1, el caso más exigente. Antes de la fecha s se usa la clasificación [B232](CRUCE_SIETE.md#b232--el-primer-contacto-fuera-de-la-cadena) exactamente como en [B238](UMBRAL_VISITANTE.md#b238--ajustar-la-probabilidad-de-impar-al-presupuesto). La visita en fecha cero de u_{K₀} se prolonga un paso, y desde la fecha k≥1 de u_{K₀} se examina la fecha i=k+1 de uₜ.

Entre s y ⌊h/20⌋ basta la cota anterior por altura. En la capa se cumple simultáneamente wᵢ(uₜ)=s+p(i−s)+O(h^(4/5)) salvo o(1) de masa. Por ejemplo, aplicar a cada prefijo libre la cota exponencial de sumas centradas de [A236](TRES_RAMAS.md#a236--conservar-también-la-exclusión-de-visitantes-de-k₀) y sumar O(h) eventos antes de cambiar de ley. El logaritmo en base dos de la razón entre la altura y el techo (y_{K₀}+1)(3/2)^b es al menos

    s(L−1)+(i−s)(pL−1)−b(L−1)−o(h).

Su coeficiente inferior por h en este tramo es ≥0,001(L−1)+0,034(pL−1)>0 por p>0,624 y L>1,5849.

Para ⌊h/20⌋<i≤H escribir xᵢ=Tⁱ(uₜ), k=H−i, γ=(1−Lp)/2>0. Denotar por Sₖ los impares en los últimos k pasos. Con probabilidad condicional al menos 1−O(exp(−cC))−o(1) para alguna c>0, simultáneamente en estas fechas,

    Sₖ ≤ pk + C/4 + γk/L.

En efecto para k≥1 la pérdida sin condicionar es ≤exp(−(C/4+γk/L)²/(8k)), usando la misma cota de sumas centradas. El exponente negativo es ≤−c₁C−c₂k con c₁,c₂>0 por desarrollo del cuadrado. Hasta M/2 se usa el factor 3/2, después O(√M) sobre una cola exponencial. El caso k=0 es inmediato. Como wᵢ(uₜ)=⌈H/L⌉+C−Sₖ en la capa, el producto de pendientes da

    log₂(xᵢ/uₜ) ≥ L wᵢ(uₜ)−i ≥ 3LC/4 + γk.

Para cada i del mismo tramo tomar los ⌊h/32⌋ pasos que terminan en xᵢ. Están dentro de la palabra libre porque 1/20−1/32>0,016. Su número esperado de impares antes de condicionar es p⌊h/32⌋, que excede b por una cantidad lineal. La probabilidad de que alguna de las ventanas tenga menos de b impares es o(1), también en la capa.

Con suficientes impares el evento M_b(xᵢ)≥U se decide dentro de esa ventana. En efecto sus últimos b impares determinan xᵢ módulo 3ᵇ por la fórmula afín. Para cualquier camino inverso de peso j≤b la divisibilidad de 2ˡxᵢ−B por 3ʲ decide su legalidad. Reducir sucesivamente la congruencia da las divisibilidades intermedias. Doblar preserva positividad y el padre impar (2x−1)/3, si es entero para x positivo, es positivo. Así la elección del representante no agrega una condición externa.

Aplicar B239 con U=2^(LC/2+γk/2), multiplicar por 3/2 y sumar en k. Se pierde a lo sumo

    (3/2) C_p 2^(−LC/64) / (1−2^(−γ/64)) + o(1).

Las ventanas pueden solaparse. Fuera de estas pérdidas se tiene xᵢ/M_b(xᵢ)>uₜ·2^(LC/4+γk/2). Por la [identidad del aditivo](../revision20261210/MAXIMO_INVERSO_POR_RESIDUO.md), cualquier origen A que llega a xᵢ con ≤b impares debe satisfacer xᵢ≤M_b(xᵢ)(A+b/3). Pero A≤y_{K₀} y y_{K₀}+b/3<42uₜ para h grande. Tomar 2^(LC/4)>42 excluye la visita. La pérdida total para el control de visitantes se puede hacer menor que 1/16 para h suficientemente grande eligiendo primero C suficientemente grande.

### Conservar los dos requisitos de separación en la capa

Conviene justificar este punto por separado. Una probabilidad de éxito constante para bits independientes no implica por sí sola éxito en un peso prefijado.

En la notación de [C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17), después de los treinta bits se comparan X con Y y X con cada Zₐ mediante el nivel J, la diferencia de los exponentes de tres en las pendientes de los sitios alineados. Los niveles iniciales son positivos. En tanto J>0 se tiene entre los valores actuales

    x = 3ᴶ y + c

con c entero fijado por el prefijo ya leído. En efecto las pendientes en v se cancelan y hay representantes enteros. La paridad de c decide si los siguientes pasos tienen paridades iguales. En caso afirmativo J queda fijo. En caso contrario sube con el siguiente bit impar de x y baja con el par.

**Hasta la mitad.** Con bits independientes, la probabilidad de que alguno de esos niveles llegue a cero en los primeros ⌊M/2⌋ pasos libres es <1/2 por [B238](UMBRAL_VISITANTE.md#b238--ajustar-la-probabilidad-de-impar-al-presupuesto). El cálculo usa (1−p)/p<47/78 y la lista de C242, independiente de la condición de altura. Este evento depende sólo de la primera mitad. El cambio de ley cuesta a lo sumo 3/2, así que se pierde menos de 3/4 de la capa.

**Primer cero tardío.** Antes de condicionar, fijar una comparación y poner t₀=⌊M^(1/4)⌋. Hay dos casos para el primer cero después de la mitad.

- Si hubo al menos t₀ discordancias, para algún j≥t₀ los primeros j signos de movimiento tienen al menos tantas bajadas como subidas. La decisión de moverse se toma antes del siguiente bit. Se puede revelar una sucesión independiente de bits para los movimientos y otra para las pausas, consumiendo el siguiente bit de la sucesión elegida en cada paso. Se obtiene la misma ley para esta comparación. Aunque el número de movimientos depende de lo leído, la probabilidad buscada es ≤∑_{j≥t₀}(2√(pq))ʲ. Basta acotar cada palabra de j signos con ≤j/2 subidas por (pq)^(j/2). La base es <1.
- Si hubo menos de t₀ discordancias, antes de la primera llegada a cero hay un tramo de m=⌊√M⌋ concordancias seguidas para M grande. En efecto las pausas de la primera mitad se reparten en ≤t₀+1 tramos. En el comienzo de ese tramo 1≤J≤t₀ porque aún debe bajar hasta cero. Por la biyección entre paridades y residuos, x≡y mod 2ᵐ durante el inicio de m decisiones iguales. Luego (1−3ᴶ)x≡c mod 2ᵐ. Esta congruencia deja a lo sumo 3ᴶ−1 residuos de x. En efecto, con A=3ᴶ−1 y 0≤v<2ᵐ, fijado el resto de Av, el cociente ⌊Av/2ᵐ⌋ distingue los v y es menor que A. Cada uno fija los m bits de x y cuesta probabilidad ≤pᵐ dado el prefijo anterior al tramo. Sumando sobre las posiciones posibles, la probabilidad es ≤M·3^t₀ pᵐ. La suma se hace sobre posiciones fijas y prefijos con J en el intervalo señalado, sin condicionar a la llegada futura a cero.

Ambas cotas decrecen más rápido que cualquier potencia inversa de M. Se puede sumar sobre O(h) comparaciones y aplicar después el factor O(√M) de la capa. La pérdida adicional es o(1).

**Las ocho rutas y los sitios físicos.** Falta la comparación Y con Zₐ de cada ruta retenida hasta W. La deriva adversa por paso bajo la ley independiente es ≤2p−1<0,262. La [prueba de A236](TRES_RAMAS.md#a236--conservar-también-la-exclusión-de-visitantes-de-k₀) da pérdida exponencial, aún o(1) tras multiplicar por O(√M). Por orden de los niveles se tienen también las comparaciones X con Zₐ. Los tramos anteriores a los treinta bits se cubren por las identidades y los descartes de C242 y A236.

Para una buena palabra fija, las igualdades entre pendientes diferentes excluyen a lo sumo un representante cada una. Los dos relojes y las comparaciones entre rutas cuestan en total O((s+1)(H+1)²) representantes por palabra por [B233](SALIDA_CRUCE.md#b233--de-los-empates-de-pendiente-a-los-encuentros-físicos) y [B237](TRES_RAMAS.md#b237--de-las-pendientes-a-los-tres-grupos-de-sitios). Se absorben en Aₕ. Las condiciones de bits, incluidas las cotas sobre M_b, se mantienen al retirar esos representantes.

### Resultado de la cuenta

La fracción conservada de la capa es al menos 1−3/4−1/16−o(1), positiva. Fijado C, Stirling da binom(M,mₕ)=Θ_C(2^(M H₂(p))/√M). Multiplicar por los representantes restantes alcanza el orden de la cota superior. La inclusión entre el presupuesto cero y el máximo hace uniformes las constantes en todos los presupuestos permitidos. No se toma ningún límite de bₕ/h.

**Consecuencia para el método.** El intervalo de A237 queda cerrado. El número de orígenes difíciles con las condiciones declaradas sigue superando la escala de la [regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32). Esto limita los certificados considerados. Las tres familias de sitios sólo se mantienen separadas conjuntamente hasta W en esta prueba. La separación hasta H de [B237](TRES_RAMAS.md) usó otra ley sin la exclusión de visitantes. La comparación que quedaba pendiente era Y frente a Zₐ hasta H en la capa de peso mₕ. [A239](RELOJ_SESGADO.md) la resuelve restando los dos relojes de X. [A240](PLAZO_SESGADO.md) prolonga también el plazo del blanco de las visitas.

## Alcance y controles

[Lean](evidencia_lean_sufijo_visitante.txt) comprueba la identidad afín y que, a peso, longitud y residuo de aditivo dados, cada código admite una sola palabra. Verifica la cota del código bajo el máximo de sufijos, la congruencia de dos sitios con paridades iguales, el límite de residuos por cociente y los márgenes indicados. La identificación de los sufijos en el árbol físico, las leyes de probabilidad, el cambio de ley, la estimación de las llegadas tardías y el orden asintótico son pruebas escritas.

El [control independiente](control_sufijo_visitante.py) calcula los máximos en todos los residuos de grados 0 a 8 por recorrido inverso y por representantes directos. Agrupa los sufijos por peso, longitud, fecha maximizadora y residuo. Verifica el código y la cota de masa por cada par de peso y fecha que contribuye al evento. El contraste de concordancias usa sitios positivos y términos independientes de distintos signos. [Resultados exactos](evidencia_sufijo_visitante.txt). La cota de cola es asintóticamente útil para U grande. Puede exceder uno en los controles cortos.

Como prueba de borde, para s=16 se recorren las 65536 palabras de 16 bits libres levantando t desde el prefijo. Entre las 8008 de peso 10 aparecen cinco primeros ceros de algún nivel después de la mitad y ninguno hasta la mitad. Esto comprueba la distinción de las dos pérdidas en el control. Un cero de nivel indica empate de pendientes, que puede ocurrir sin encuentro físico. En este control se usa p=5/8, sin las restricciones de altura y divisibilidad ternaria del conteo asintótico.

    python3 -B control_sufijo_visitante.py --longitud 16 --grado 8 --sesgo 5 8 --umbral 2 --paridades 10 --capa 16 10
    python3 -B preparar_relevo.py --salida "$D/lean" SufijoVisitante
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
