# Camaleonas · Un término de raíz en el número de diferencias

[Camaleonas](../CAMALEONAS.md) · [Plazos por orden](ORDEN_CAMALEONAS.md) · [Resultado general](RaizGiros.lean) · [Cota explícita](ExcesoRaiz.lean) · [Sin vuelta](SinVueltaUno.lean)

Sea T(x)=x/2 para x par y (3x+1)/2 para x impar. En un ciclo positivo que evita el 1, con período mínimo n, comparamos una vuelta completa de paridades con su rotación h, 0<h<n. Escribimos d=min(h,n−h) y s para el número de entradas de distinta paridad. Todas las fases y todos los giros están incluidos. No se presupone una distribución sobre los bits.

Ponemos α=log₂ 3 y L=log n / log α. **Si L≥33554432, cada giro propio exige s≥L+√L/10 diferencias.** La [prueba en Lean](ExcesoRaiz.lean) usa la forma homogénea de [Rhin](GIROS_CAMALEONAS.md#mapa-índices-y-premisas) como premisa externa. No requiere la verificación de Bařina. El umbral se refiere a L, de modo que n debe ser enorme. Para períodos moderados sigue siendo útil la [cota de 102](AJUSTE_CAMALEONAS.md) con las dos premisas.

La desigualdad de partida es [plazo_raiz](RaizGiros.lean). Para todos los enteros S≥82, t≥0 con s≤S y 2t²≤S se tiene

    n (13/12)^t ≤ 49 S² α^S.                                     (1)

El presupuesto S puede superar las diferencias reales. Con Bařina y Rhin sabemos s≥102, así que podemos elegir directamente S=s y t=⌊√(s/2)⌋ a cualquier escala. Toda la deducción de (1) está en Lean. Ni abc ni LBH son premisas.

Al agregar la estimación de Evertse se obtiene una [cota según el orden](../cadenas/ORDEN_EXACTO_CAMALEONAS.md) que alcanza 2L−O(ln L) para todos los giros propios. Esa mejora asintótica no proporciona un umbral numérico.

## La pérdida de un bit

Para positivos z, el paso impar cumple T(z)+1=3(z+1)/2 y el par cumple T(z)+1≤3(z+1)/4. Respecto de un paso impar, cada par resta al menos un bit al crecimiento de log₂(z+1). Esto motiva el desplazamiento por uno de la [altura móvil](AlturaUno.lean).

En cualquier órbita positiva xᵢ=Tⁱ(x) comparamos las entradas i e i+d, para d≥1. La ventana empieza en i y contiene las d entradas hasta i+d−1. Tiene peso pᵢ igual a su número de impares y altura

    Hᵢ = 1+d + (1/d) Σ_{j=0}^{d−1} log₂(xᵢ₊ⱼ+1).

Se verifica Hᵢ₊₁−Hᵢ≤α−2+pᵢ/d, restando los extremos. Esta altura está entre la calculada con log₂ x y esa misma altura más uno. En particular, si x_d<2^b, entonces H₀≤b+2d+2.

Supongamos que las fases siguen siendo distintas tras N comparaciones. Cortamos tras cada desacuerdo. En un tramo de longitud u las primeras u−1 paridades de ambas fases coinciden. Por la [divisibilidad de la diferencia](RotacionesCamaleonas.lean), 2^(u−1) divide xᵢ−xᵢ₊d. De ahí u≤Hᵢ. El peso permanece constante para los u incrementos de la altura. Al corte cambia en una unidad. Si A y B son las alturas inicial y final del tramo, [TramoUno](TramoUno.lean) da

    B ≤ R(p) A,       R(p)=max(1,α−1+p/d) ≤ α.

El tramo sin corte al final cuesta como máximo su altura inicial, también cuando no hay más entradas.

## Dos formas de perder altura

Los [factores](FactoresUno.lean) dan R(p)≤12α/13 si 6p≤5d. Si p<d, dan (1+1/(2d))R(p)≤α. Definimos γ=1+1/(2d). La segunda desigualdad se aplica al menos una vez por pareja de tramos que terminan en desacuerdo, porque sus pesos son distintos.

Para concatenar las cotas se usa N+6H₀. Si un grupo consume u≤KA, acaba a altura B con DB≤GA y satisface (K+6)D≤6G, se tiene

    (u+U+6A) DE ≤ 7A GF

siempre que (U+6B)E≤7BF y 0≤E≤F. Para verlo basta agrupar D(7F−6E)B y usar 7F−6E≥0. Las variables son no negativas. [AcumularUno](AcumularUno.lean) prueba esta regla y el caso de un tramo con K=1, G=α y D=1 o 13/12. Para [dos tramos](ParejasUno.lean) sirven K=3, G=α² y D=γ, por 3/2≤α≤2 y γ≤3/2.

**Consecuencia sin vuelta ni hipótesis externas.** Si x>0 y Tᴺ(x)≠Tᴺ⁺ᵈ(x), y s cuenta las discrepancias en 0≤i<N para esas dos fases, [sin_vuelta](SinVueltaUno.lean) prueba

    N γ^⌊s/2⌋ ≤ 7 H₀ α^s.                                        (2)

Cuando s es impar se separa el primer tramo. Con d fijo, una trayectoria sin repeticiones necesita al menos log(N)/log(α/√γ)−O(1) diferencias. La constante de esta consecuencia escrita puede depender de x y d. Es una condición necesaria de crecimiento de las discrepancias. No impide que haya una trayectoria divergente.

## Recuperar el mismo factor para todos los anchos

En un ciclo se puede invertir el giro y empezar d pasos antes del mínimo. Entonces x_d≤x₀. Como 3^p₀ x₀≤2^d x_d, se cumple 3p₀≤2d. Además s es par, pues las dos palabras tienen igual peso. Supongamos primero 2t²≤s.

- Si d≥6t, durante los primeros t tramos con desacuerdo se tiene p≤p₀+t≤5d/6. Hay un factor 13/12 en cada uno.
- Si d<6t, hay al menos t² parejas. Para t positivo, γ^t≥1+t/(2d)≥13/12 por Bernoulli. Se obtienen t veces los mismos 13/12. El caso t=0 es inmediato.

Así resulta n(13/12)^t≤7H₀ α^s. La demostración de [LecturaUno.ambos](ParejasUno.lean) permite también un prefijo con dos fases distintas al final si x_d≤x₀ y s es par.

## Eliminar el ancho y el mínimo

Por el [plazo anterior](CotasUniformes.lean), s≤S y S≥82 implican n<2^(S−15) usando Rhin. Luego b=15S basta para el mínimo m≤n^15. Quedan dos casos, demostrados sin fijar S en una tabla.

**Si d≤S²**, entonces H₀≤15S+2S²+2≤3S². Esto da 21S² en el lado derecho de (1) para S=s. Para un presupuesto mayor se usa t′=max(0,t−(S−s)). Se verifica 2t′²≤s y (13/12)^(t−t′)≤α^(S−s), de modo que el límite sigue valiendo.

**Si d>S²**, la [reducción de desplazamientos](DesplazamientoUno.lean) da

    n ≤ S F(16S,⌊S/2⌋)+S²,                                       (3)

donde F es el [plazo de la comparación desde un ancho en bits](PlazoDesacuerdos.lean). Para ver la alternativa se usan dos aproximaciones del giro. La primera da |h−kn|<D con D≤F(16S,⌊S/2⌋). La segunda da |vh−wn|<C con 1≤v≤S y C≤S². Si n>SD+C, el entero vk−w tiene valor absoluto menor que uno. Debe ser cero. Entonces |h−kn|<C y d<C, imposible.

Para B≥12 se comprueba por inducción F(B,k)+2B≤3B(5/3)^k. Basta que el ancho siguiente esté entre 3B/2 y 5B/3. Por (3), n≤49 S²(4/3)^S. Como t≤S y (4/3)(13/12)≤α, obtenemos (1). Las dos alternativas están en [PeriodoUno](PeriodoUno.lean).

## Del factor a la raíz

Tomamos t=⌊√(S/2)⌋ para S≥33554432. Entonces t≥4096. La [absorción del factor polinómico](AbsorberRaiz.lean) usa

    49 S² ≤ 196(t+1)^4 ≤ (101/100)^t,
    n (325/303)^t ≤ α^S.

La segunda desigualdad de la primera línea empieza en t=4096 y se propaga porque (1001/1000)^4≤101/100. Como (325/303)^7≥8/5≥α, obtenemos 7L+t≤7S. Además L≤S<2(t+1)² y 7√L≤10t. Por tanto L+√L/10≤S. Si L≥33554432, usar primero S=33554432 excluye cualquier s menor que ese umbral. Después se usa S=s.

**Consecuencia asintótica escrita.** Con L creciente, (1) da incluso

    s ≥ L + [log(13/12)/(√2 log α)] √L − O(log L).

El coeficiente es aproximadamente 0,12289. Si s≥2L la conclusión es inmediata. Si s<2L, tomar logaritmos en (1) da primero s≥L−O(log L). Por tanto √s≥√L−O(log L/√L), y se sustituye en el mismo cálculo. Esto mejora la [cota anterior](GIROS_CAMALEONAS.md#otros-períodos-y-media-vuelta) L−O(log L). En Lean se certifican (1) y el coeficiente explícito 1/10 desde el umbral indicado. No se afirma optimalidad de ninguno de los coeficientes.

## Reproducción

Desde esta carpeta se puede ejecutar el [control exacto](control_raiz.py) o repetir la cadena con las [dependencias locales](GIROS_CAMALEONAS.md#reproducir-la-prueba).

    python3 -B control_raiz.py --origenes 256 --ancho 33 --pasos 100 --maximo 2048
    sh comprobar_giros.sh

El control contrasta con productos de enteros los cambios de altura en 425206 tramos. Prueba (2) en 550768 prefijos que conservan fases distintas, 275395 de ellos con un número impar de diferencias. Se detiene cada comparación en su primera reunión. Comprueba también S de 82 a 2048 y los bordes de t=4096 y t=4097. La [salida](evidencia_raiz.txt) tardó 2,20 s y el máximo residente fue 13364 KiB.

El [script común](comprobar_giros.sh) compiló desde una carpeta temporal vacía 4 módulos de base y 70 de esta carpeta con Lean 4.32.2 y Mathlib preparada. Los nueve controles coincidieron con la evidencia. La ejecución tardó 271,43 s con 5117396 KiB de máximo residente por proceso. Se reprodujeron las [224 consultas de axiomas](axiomas_giros.txt), 209 de Camaleonas, sin `sorryAx`. Para `plazo_raiz`, `exceso_raiz` y `sin_vuelta` aparecen sólo `propext`, `Classical.choice` y `Quot.sound`. Las hipótesis de cada resultado figuran en su tipo.

El cotejo de nombres en orden incluye dos formas de respuesta. Hay 223 que declaran dependencias y una, `Camaleonas.numeros_plazo`, que no usa ningún axioma. Al contar sólo la primera forma se omitió esa consulta en las cifras de Peso, Cierre y Ajuste, corregidas a 170, 183 y 194 respectivamente. Se conserva la salida original de Lean.

    grep -Ec 'depends on axioms|does not depend on any axioms' axiomas_giros.txt

Con `leanchecker` y un hilo se volvieron a comprobar los once módulos de esta extensión desde sus importaciones compiladas en 36,31 s. Este repaso usa el mismo núcleo.
