# Vicuñas. Diferencia de pesos en una primera fusión alta

En el atajo positivo, una llegada de h pasos con r salidas impares tiene ganancia G=3ʳ/2ʰ. Dos orígenes a<b llegan a un mismo sitio y. Se supone que la llegada desde a es la primera y que sus entradas son ≥a. La llegada desde b admite cualquier reloj. Si Gᵦ>Gₐ, decimos que hay inversión. Si el camino de b dio vueltas al blanco, tomar su primera llegada sólo aumenta su ganancia. Para dos primeras llegadas el cociente no cambia al quitar el sufijo común y se puede estudiar en su primer encuentro. La diferencia de pesos de esas dos primeras llegadas se conserva al quitar el sufijo. Las cotas de abajo sobre la llegada indicada desde b se aplican directamente al producto, incluso si esa llegada es posterior.

Una inversión obliga a que b−a=O(a^η) y a que |rᵦ−rₐ| sea al menos de orden a^((1−η)/13,3) para a grande, con algún η<H₂(log₃2). La primera condición limita los orígenes y la segunda limita la **diferencia** de pesos aunque ambos caminos sean largos. Para las dos rampas con ausencia de visita equilibrada se obtienen umbrales numéricos mediante un argumento efectivo independiente de ese exponente asintótico.

## El producto a lo largo de la llegada menor

Sea ρₐ=Π(1+1/(3z)), con un factor por cada salida impar del camino desde a. Entonces y/Gₐ=aρₐ y y/Gᵦ≥b. Por tanto

    0 < log(Gᵦ/Gₐ) ≤ log ρₐ − log(b/a) < log ρₐ.

Las entradas de la primera llegada son distintas. La suma de sus recíprocos para z≥a es O(a^(η−1)), uniformemente en la órbita, por (P3) de Weaver con t=1. En particular b<aρₐ y log ρₐ=O(a^(η−1)). Es aplicable aunque el futuro llegue a un ciclo. Si d=rᵦ−rₐ y e=hᵦ−hₐ, el logaritmo de la razón es d ln 3−e ln 2. Para a suficientemente grande, d≠0 y |e|≤2|d|+1. La cota homogénea de Rhin con exponente 13,3 da el desfase anunciado, ajustando la constante para los primeros coeficientes. En el primer puesto, si M es la máxima ganancia sin presupuesto y a es el mínimo físico, resulta también el intervalo **a≤y/M≤a+O(a^η)** a todo reloj. La cota inferior usa una palabra que alcanza M, y la superior, la llegada desde a. [Weaver, (P2) y (P3)](https://rstation.ai/problems/collatz/papers/28) y [enunciado original de Rhin](../cst20260930/revision_rozier_20261016/REVISION.md)

## Cota efectiva para una primera llegada por encima de R

Elija C=256 y R=3·2ᴷ>2C. Para un tramo con entradas distintas ≥R, incluso si el extremo baja a R/2, se tiene

    log ρ ≤ C/(R/2−C) + ((C+1)/3) R/(R−C)
           · [2(K+1)/R + (47/60) qᴷ/(1−q)] = H(K),
    q = 966325/1000000.

Adaptamos la [cota de Pandas para tramos altos](../revision20261209/PANDAS_CARGA_Y_RESIDUO.md). Desde cada entrada x se prueba su palabra simbólica desde C y se corta en el primer retorno a ≤C en hasta l=⌊log₂(x/3)⌋ pasos disponibles. Con el cambio de variable x−C, el coste logarítmico de ese bloque es ≤0, porque si su mapa afín es Gx+v se cumple GC+v≤C. Se suman las diferencias del potencial log(x/(x−C)). Su coste terminal es ≤C/(R/2−C). Sin retorno, o si faltan pasos para completar la ventana, se avanza un paso. El coste trasladado de un par es negativo. Para un impar es ≤(C+1)/(3(x−C)).

Desde v≥C, las dos imágenes virtuales son v/2 y (3v+1)/2. La media de sus raíces cuadradas dividida por √v es ≤(1+√(3+1/C))/(2√2)<q. Eliminar los retornos a ≤C sólo disminuye la suma de los pesos. Cada palabra viva pesa al menos √C al terminar. La fracción de palabras vivas de longitud l es así ≤qˡ. Para cada una hay como máximo tres entradas en [3·2ˡ,6·2ˡ), una por resto en cada bloque binario. Sus recíprocos suman ≤(1/3+1/4+1/5)2⁻ˡ por la biyección de paridades. Los últimos l sitios del tramo en cada escala aportan en total ≤2(K+1)/R. Estas cotas dan H(K). El censo se limita a las comparaciones racionales de las constantes y las aproximaciones logarítmicas. El argumento del producto cubre todos los tramos del dominio.

## Comparación con los sitios anteriores al descenso de las rampas

Póngase m=2ᵗu−1. Tras i≤t salidas impares, el cociente entre el sitio y su ganancia P desde m vale m+1−(2/3)ⁱ. Una división conserva el cociente. Tras la palabra Oᵗ E O, el cociente pasa a m+1−2ᵗ/3^(t+1), valor que conservan las mitades sucesivas. En todos esos sitios m≤y/P<m+1.

Si una antepasada a<m llega con ganancia inferior a P antes de bajar de a, entonces aρₐ>y/P≥m. Para a≥2, la [cota local de Pandas para entradas distintas mayores que uno](../revision20261209/PANDAS_SIN_RECORDS.md) da ρₐ<4. Para a=1 la primera llegada posible tiene destino 1 o 2 y el mismo límite es inmediato. Así a>m/4 y se puede usar K=t−4. En las progresiones certificadas de la [cobertura](COBERTURA_DE_VISITAS.md), j=⌊log₂3^(t+1)⌋ y u>2^(j+1−t), de modo que m>2^(j+1) y se puede tomar K=j−3. Los valores siguientes se redondean hacia abajo en la última columna.

| Rampa y condición | K | Cota superior para log(Gₘ/Gₐ) | Diferencia de pesos que exigiría la inversión |
|---|---:|---:|---:|
| t=2048 | 2044 | 2⁻⁹⁰ | >5,22·10²⁶ |
| t=2048 y u>2^(j+1−t) | 3244 | 2⁻¹⁴⁹ | >2,52·10⁴⁴ |
| t=4096 | 4092 | 2⁻¹⁹¹ | >1,77·10⁵⁷ |
| t=4096 y u>2^(j+1−t) | 6490 | 2⁻³⁰⁹ | >2,75·10⁹¹ |

Para verificar un umbral 2⁻ᴮ se acotan ln 2 y ln 3 por las series de 2·atanh(1/3) y 2·atanh(1/2), redondeando hacia fuera. Se aproximan las razones de reloj e a peso d por fracciones vecinas p/q<u/v alrededor de ln 3/ln 2, con uq−pv=1. En las dos fracciones extremas se certifica |d ln 3−e ln 2|≥2⁻ᴮ, con signos opuestos. Para 0<d<q+v, escriba (d,e) como combinación entera de (q,p) y (v,u). Ambos coeficientes positivos requerirían d≥q+v. Si tienen signos opuestos, los valores absolutos de los errores se suman. Con un coeficiente cero se tiene un múltiplo de un extremo. Por tanto el error no baja del umbral. La fracción (p+u)/(q+v) da aquí el primer d con error absoluto estrictamente menor. Para d=0 basta la separación ln 2. La salida conserva los enteros completos y cada par de vecinos. [Lean](VicunasDesfaseFusion.lean) verifica las coordenadas enteras, sus signos y la exclusión de un error pequeño entre los vecinos a partir de márgenes racionales. El límite del producto y el paso a los logaritmos tienen prueba escrita. [Verificador](cotejar_desfase_en_la_fusion.py) y [evidencia](evidencia_desfase_en_la_fusion.txt)

**Consecuencia para buscar una visita.** En cada fila sea D₀ el primer d admisible que da el programa y sea rₘ el peso del candidato hasta el sitio. Para cualquier presupuesto S<rₘ+D₀, si llega algún origen menor con ≤S impares, llega uno dentro de ese mismo presupuesto con ganancia ≥P. En efecto, elija el menor origen que llega con ese presupuesto. No pudo bajar de sí mismo en el camino. Al ser rₘ<D₀, una inversión le exigiría al menos rₘ+D₀ impares. Para los sitios anteriores al primer descenso, una ganancia estrictamente mayor que P certifica por sí sola un visitante menor, pues su origen es <m+1 y una vuelta desde el propio m no mejora su primera llegada. A ganancia igual se compara el origen. En las dos progresiones certificadas el empate de otro origen anterior al descenso ya está excluido por la unicidad al último sitio.

La condición de coste enorme sólo se aplica a una visita menor para la que faltaría un testigo de ganancia al menos P dentro del presupuesto. Una visita con ganancia superior sigue pudiendo ocurrir mucho antes. El argumento asintótico incorpora (P3) y Rhin. La tabla y la reducción de búsqueda tienen prueba escrita con certificados enteros y conservan el límite en t de las dos progresiones.
