# Ratón, Leonas, Cigarras y Vicuñas · Dos tiempos hasta la primera caída

17 de diciembre de 2026 · C185, B176 y A175 · [Ley de escala](MINIMOS_ESCALA.md) · [Evidencia](evidencia_reloj_minimos.txt)

Elegir uniformemente uno de los mínimos mayores que 1 y a lo sumo X de la red bajo M. Usar T(x)=x/2 para x par y (3x+1)/2 para x impar, con fechas desde cero y prolongación tras 1. Suponer el mismo régimen que en la [cuenta de mínimos](MINIMOS_ESCALA.md),

    X→∞,    K=M/X→∞,    K·X^β/(log X)^(3/2)=o(X),     β=H₂(log₃ 2).

Escribir m para el mínimo elegido, J para la fecha de la primera visita exterior a z=27u+20 desde la fecha dos y τ para la primera fecha con T^τ(m)<m. Ambas fechas existen y J<τ salvo en una proporción que tiende a cero. Para definir variables en todo el espacio se pueden asignar ceros a los tiempos en esa excepción. Usar logaritmos naturales y poner

    a=ln K,      μ=(3/4)ln 3−ln 2,      ν=ln 2−(1/2)ln 3,
    v₁=3(ln 3)²/(16μ³),                  v₂=(ln 3)²/(4ν³).

**Los dos tiempos centrados y normalizados convergen conjuntamente a dos normales estándar independientes.**

    ((J−a/μ)/√(v₁a),    (τ−J−a/ν)/√(v₂a))  ⇒  (N₁,N₂).

En consecuencia (τ−(1/μ+1/ν)a)/√((v₁+v₂)a) converge a una normal estándar y τ/ln K tiende en probabilidad a 1/μ+1/ν≈14,5966755. El primer término corresponde a llegar a la marca. El segundo mide el descenso posterior. Esta conclusión en distribución deja abiertas las medias sin truncar y no afirma que todas las órbitas bajen.

## Longitud de la rama ganadora

Tomar h=⌊log₂ X⌋ y L=⌊3h/8⌋. La [estimación de palabras largas](MINIMOS_ESCALA.md) y el recuento de pendientes permiten omitir o(X/K) mínimos para los que J>L o τ>h, incluyendo fechas inexistentes. Se puede limitar z/M a [9/8,A] perdiendo una fracción O(1/A)+o(1). También se puede pedir m≥δX con 0<δ<1 fijo. En efecto el equivalente aplicado a ⌊δX⌋ con el mismo techo M da una fracción omitida que tiende a δ².

Para la raíz ternaria de Haar condicionada a G>D, el [reloj del máximo de ganancia](../revision20261210/COLA_EXACTA_GANANCIA.md#longitud-del-máximo-y-exceso-sobre-el-umbral) tiene límite normal tras centrar por (ln D)/μ y dividir por √(v₁ ln D). Se usa ese resultado del laboratorio y la misma [cota positiva de Weaver](https://rstation.ai/problems/collatz/papers/207/v1) que en la ley de escala.

El límite se conserva al aplicar el filtro finito de primeras marcas. En efecto, en cualquier prefijo inverso fijo w, el resto se mide en Haar uniforme con umbral D/g(w) y el reloj suma la longitud de w. Ambos cambios de centrado son acotados. La masa con dos prefijos ganadores distintos a esa profundidad es o(D^(−2)), como en la prueba del equivalente. Por tanto para cualquier intervalo fijo del tiempo normalizado se obtiene el mismo factor de probabilidad normal en todas las ramas. Se pueden imponer los residuos y ganancias de las primeras d fechas usando tres unos posteriores a d y luego el límite en la profundidad del prefijo.

Se detalla la transferencia para evitar confundir el reloj del máximo con el de una visita cualquiera. En una subbanda s=z/M entre b y c dentro de [9/8,A], usar umbrales (b−ε)K y cK. El coste de las raíces donde los tests de ganancia difieren se acota por la diferencia de las dos colas. Se hace despreciable en la suma al refinar la partición y enviar ε a cero. El centro ln D difiere de a en O_A(1) para todos estos umbrales.

Para el filtro de marcas anteriores a la actual, excluir todas las ramas de ganancia superior al umbral menor que tengan una infracción más allá de d. Aquí hace falta controlar incluso las prolongaciones después de un primer cruce. Se puede hacerlo para la rama del máximo usando el siguiente argumento. Bajo P*, la masa Haar de todas las palabras de longitud j con gⱼ>D que pasan por gᵢ≤8A/9 en alguna fecha d<i≤j está acotada, sumando en j e i, por

    Σ_{i>d} E* [1_{gᵢ≤8A/9} Σ_{t≥0} E* [1_{gᵢg′ₜ>D}/(gᵢg′ₜ)² | gᵢ]],

donde g′ usa bits independientes. Para cualquier y>0 la suma interior con gᵢ=y es O(D^(−2)) uniformemente en y. Agrupar ln(yg′ₜ/D)>0 en intervalos unitarios. El número medio de visitas del paseo de deriva μ a cualquier intervalo unitario está acotado uniformemente. Tras la primera visita, para volver t pasos después el incremento acumulado debe ser a lo sumo 1, suceso de probabilidad a lo sumo exp(1/2)ρ^t por el momento de orden −1/2, ρ=(1+√3)/(2√2)<1. Sumar los factores exp(−2k) de los intervalos k≥0. La expresión completa es O_A(D^(−2)ρ^d). La cota de longitudes >L del equivalente también cubre todas las palabras, incluida la máxima.

Así, salvo errores de proporción arbitrariamente pequeña, el máximo relevante se mide en las palabras de longitud ≤L, supera cK y su rama cumple las restricciones de las marcas. La solución se decide módulo 3^(L+3) junto con la subbanda real. La igualdad límite de ganancia en un filtro de profundidad fija se trata omitiendo subbandas arbitrariamente estrechas en los finitos puntos de corte.

## Del máximo a la fecha del mínimo físico

El antepasado de ganancia máxima está en [1,X] y tiene esa primera marca. Por minimalidad es al menos m. A la inversa, m llega a z dentro de L pasos. Dos visitas a un mismo z desde x≤y en fechas i,j≤L cumplen

    6^L≤x   ⇒   3^(rⱼ(y))·2ⁱ ≤ 3^(rᵢ(x))·2ʲ,

donde rₙ cuenta los impares de las primeras n entradas. Si se diera el orden contrario, al cancelar la menor potencia de dos quedaría una diferencia entera de al menos uno entre multiplicadores. La corrección aditiva acota entonces x estrictamente por 3^(rᵢ(x))·2^máx(i,j)≤6^L. [RelojMinimos](RelojMinimos.lean) verifica la desigualdad en enteros. Como 6^L=o(X), se aplica con x=m≥δX. Dos ganancias iguales tienen la misma longitud por factorización única. Se obtiene el reloj J atribuido al máximo.

## Independencia de las paridades posteriores

En cada subbanda anterior, el test ternario y el reloj del máximo truncado se pueden combinar con cualquier condición sobre las L primeras paridades desde z. Esta última depende solo de z módulo 2^L por la biyección de paridades. El teorema chino del resto une las condiciones. El período conjunto 2^L·3^(L+3)=27·6^L es o(M). En cada subbanda fija todas las clases conjuntas tienen error relativo o(1) respecto de la frecuencia de un período completo. Esto vale también para sus uniones.

Por ello, frente a cualquier suceso del primer reloj normalizado, los primeros L bits posteriores tienen la ley uniforme independiente con error que tiende a cero tras hacer desaparecer las exclusiones. La afirmación se refiere al entero z elegido mediante la ley de los mínimos. Se permite que el test binario dependa de X y M.

## El tiempo de bajada

En los bits justos definir Sᵢ=i ln 2−rᵢ ln 3. Sus incrementos tienen media ν>0 y varianza σ²=(ln 3)²/4. Hasta L se cumple

    z exp(−Sᵢ) ≤ Tⁱ(z) < (z+2^L) exp(−Sᵢ).

Mientras z/M≤A y m≥δX, el primer instante de bajada desde z hasta debajo de m queda entre los primeros cruces estrictos por S de a y a+ln((A+1)/δ), si ambos ocurren a tiempo. Se usa también z≥M y m≤X. Por [precedencia de la marca](AntesDelEvento.lean), esta duración es τ−J.

Para un umbral a+O(1), tomar n=⌊a/ν+t√(v₂a)⌋. El máximo de S hasta n difiere de Sₙ en una variable acotada en probabilidad uniformemente en n. Al invertir el orden de los incrementos, esa diferencia tiene la ley del máximo de −S hasta n. Su cola se acota geométricamente en el nivel usando E exp(−Sᵢ/2)=ρ^i y sumando. Por el teorema central del límite, la probabilidad de cruce hasta n tiende a Φ(t). Además n<L para todo t fijo y X suficientemente grande porque log₂ K≤0,051 log₂ X y ν/ln 2>0,20. Ambos cruces ocurren hasta L con probabilidad que tiende a uno.

Los sucesos de esos cruces dependen solo de los bits posteriores. La comparación con umbrales deterministas permite aplicar la independencia anterior aunque m figure en la fecha de caída. Hacer δ→0 y A→∞ elimina las restricciones. Esto prueba la convergencia conjunta. La transferencia y los límites son pruebas escritas.

## Control

    python3 -B control_reloj_minimos.py --techos 1024 16384 262144 1048576 --factores 2 4 8 16 --plazo 1024 --largos 1 2 4 8 12 --origenes 4096

El [control](control_reloj_minimos.py) contrasta ganancias al coincidir dos trayectorias cortas y reconstruye las dos fechas desde las componentes. Con M=1048576 y X=131072 se observan 441 mínimos, todos con caída hasta la fecha 1024, pero solo 15 hasta h. Los factores fijos del control sirven para revisar la descomposición de fechas. No constituyen una prueba del límite.
