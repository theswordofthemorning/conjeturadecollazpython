# Ratón, Leonas, Cigarras y Vicuñas · Mínimos que tardan una escala diádica

17 de diciembre de 2026 · C128, B119 y A118 · [Suma de períodos](SUMA_PERIODOS.md) · [Evidencia](evidencia_demora_diadica.txt)

Trabajar en los positivos con T(a)=a/2 para a par y (3a+1)/2 para a impar, prolongado tras 1. El techo M es entero positivo y h=⌊log₂ M⌋. Llamar pendiente a x si Tⁱ(x)≥x en todas las fechas 1≤i≤h. Sea p=log₃ 2, β=H₂(p) y B(M)=M^β/(log M)^(3/2) para M>1.

**Hay Θ(B(M)) pendientes** en cada una de las tres poblaciones siguientes, al tender M a infinito.

1. Los vértices aislados mayores que 1 en la [red bajo M](TECHO_TERMINAL.md).
2. Los mínimos mayores que 1 de sus componentes.
3. Todos los positivos hasta M.

Por tanto **M/24 − Θ(B(M)) mínimos mayores que 1 tienen primera caída en las fechas 1 a h**. Cada una exige un valor ordinario mayor que M antes de la caída. La diferencia de orden B(M) tiene signo determinado. En efecto, hay C(M)−1 mínimos mayores que 1, con [C(M)−1=M/24+O(B(M)/log M)](SUMA_PERIODOS.md). Una órbita bajo M hasta un valor menor uniría al mínimo con ese valor. La condición de pendiente por sí sola permite cualquier evolución posterior.

## Dos recuentos enteros

Para palabras de longitud l, sean rᵢ los unos de sus primeros i bits. Contar en I(l) las que cumplen 2ⁱ≤3^(rᵢ) para todo i≤l y en J(l) las que cumplen 2ⁱ<2·3^(rᵢ). La palabra de x usa las paridades de las entradas x hasta T^(l−1)(x). Se tiene

    3^(rᵢ) x ≤ 2ⁱ Tⁱ(x) < 3^(rᵢ) (x+2ⁱ).

La primera barrera basta para evitar la caída hasta l. La segunda es necesaria si x≥2ˡ, pues x+2ⁱ≤2x. Por la biyección de paridades en una progresión de paso impar, la capa [2ˡ,2^(l+1)) contiene a lo sumo J(l) pendientes para l≤h. Esto da la cota superior Σ_{l=0}^h J(l). [BarreraInferior](BarreraInferior.lean) verifica la suma en la progresión y [DemoraDiadica](DemoraDiadica.lean) las comparaciones y la suma de capas.

Para h≥15 poner l=h−15 y tomar

    a=⌊M/8192⌋+1+u,    0≤u<2ˡ,    x=6144a+511.

Se cumple 3M+1<4x y x≤M. El origen es terminal por x≡7 módulo 12, x+1=2⁹(12a+1) y 3⁹(12a+1)≡3 módulo 4. Toda bajada desde otro vértice bajo M acaba a lo sumo en (3M+1)/4, luego x está aislado. Nueve entradas impares, una par y una impar dan

    T¹¹(x)=177147a+14762>16x

sin caída previa. La progresión de paso impar permite elegir I(l) valores de u con l entradas que respetan la primera barrera a partir de T¹¹(x). Los cuatro pasos restantes dividen como máximo por 16. [AisladosDiadicos](AisladosDiadicos.lean) certifica que hay al menos I(h−15) aislados pendientes para todo M≥32768.

## De las barreras al orden exacto

Para l≥1, tomar w=⌈pl⌉. En cada palabra de peso w, rotar después de un mínimo de rᵢ−pi. Todos los prefijos de la rotación tienen suma centrada no negativa, incluso si cruzan el final, pues w−pl≥0. Cada resultado tiene a lo sumo l preimágenes. Por Stirling,

    I(l) ≥ binom(l,w)/l ≍ 2^(βl)/l^(3/2).

Para J(l) usar la [estimación de permanencia](LONGITUD_PREFIJOS.md) de las sumas Sᵢ=rᵢ−pi bajo bits independientes con probabilidad p de 1. Es una medida auxiliar sobre palabras. La barrera es Sᵢ>−p. Escribir rₗ=⌊pl⌋+j, con j≥0 por la barrera final. El bloque inicial de ⌊l/3⌋ letras debe evitar la barrera inferior. Su probabilidad es O(1/√l). En el bloque final de igual longitud, leído al revés, Sₗ−Sₗ₋ᵢ<j+p. Su probabilidad es O((j+1)/√l). Fijados ambos bloques, el central completa un peso exacto con probabilidad O(1/√l).

Dividir por el peso individual de cada palabra, comparable a 2^(−βl)·(p/(1−p))^j. La suma de (j+1)((1−p)/p)^j converge, por lo que J(l)=O(2^(βl)/l^(3/2)). En la suma de capas, l≥h/2 admite una serie geométrica desde el extremo h y las capas inferiores aportan O(2^(h/2)) por conteo bruto. El desplazamiento fijo de quince unidades en la cota inferior solo cambia constantes. Esto prueba el orden para las tres poblaciones por inclusión. Las estimaciones asintóticas son pruebas escritas.

## Control

    python3 -B control_demora_diadica.py --techos 1 2 7 16 17 1024 32767 32768 65535 65536 262144 --anchos 0 1 4 8 16 32 64 128 256 --exhaustivo-hasta 16

El [control](control_demora_diadica.py) compara árboles y órbitas en las capas completas de anchura 0 a 16. También construye las componentes bajo cada techo y comprueba la familia de aislados. En M=262144 hay 10923 mínimos mayores que 1. Bajan 8028 hasta la fecha 18 inclusive y quedan 2895 pendientes, de los que 1201 están aislados. En el intervalo entero hay 7496 pendientes incluyendo 1.

La [construcción por sufijos](CAIDA_DIADICA.md) conserva el orden de los pendientes al exigir además que bajen en una de las dos fechas siguientes.
