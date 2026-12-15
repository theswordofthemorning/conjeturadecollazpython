# Gatas y Ratón · El tamaño límite en la primera visita

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Garantía afín](TAMANO_VISITANTE.md) · [SQLite](VARIACIONES.md) · [Recorrido](RECORRIDO.md)

**Con uno, dos o tres pasos, la visitante más pequeña puede acercarse tanto como se quiera al tamaño del origen. Con cuatro a quince pasos, el supremo baja exactamente a 459/512, el 89,6484375 %.** En ambos casos se exige llegar en la primera fecha. Para los doce presupuestos del segundo grupo vale además 512u+951≤459n.

Los dos límites se refieren al origen físico n. Para una misma fórmula válida en todos los levantamientos, incluso si se pierde el marco, el corte óptimo para J=4,…,15 es **896485 millonésimas**. El límite superior al crecer la fecha sigue siendo 459/512. El supremo afín global exacto queda abierto. Para J≤3 queda descartado todo ahorro porcentual fijo. El [calendario de uno](CALENDARIO_UNO.md) reduce el problema de transferencia al levantamiento cero bajo la separación de Rhin. Sigue abierto ese caso.

## Enunciado y cota superior

Sobre los enteros positivos se usa T(x)=x/2 si x es par y (3x+1)/2 en otro caso. Se continúa tras 1. Sean xᵢ=Tⁱn, yᵢ=Tⁱ(n+1), con pesos pᵢ y qᵢ de entradas impares en [0,i). Hasta H inclusive se exige xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n. En H se pide x_H=y_H y p_H=q_H.

Para cada J se toma la primera fecha i≤H que admite Tʲu=xᵢ, 0≤j≤min(i,J), 0<u<n. En esa fecha se minimiza u. El supremo recorre las parejas (n,H) que admiten la visita. Siempre u/n<1. Para J entre 4 y 15 se distinguen tres casos, usando las [primeras visitas](PRIMERAS_VISITAS.md) y escribiendo x=xᵢ.

1. Si uno y cuatro llegan por primera vez juntos, [la clasificación simultánea](TAMANO_VISITANTE.md#si-la-primera-fecha-de-uno-coincide-con-la-de-cuatro) da 2x≤3n. Para 500x≤643n sirve u=(2x−1)/3. En los demás casos x≡47 módulo 81 y sirve u=(16x−23)/27.
2. Si cinco se adelanta a cuatro, las [dos firmas](ADELANTO_QUINTO.md) dan x≡20 módulo 81 y 500x≤1013n. Sirve u=32⌊x/81⌋+7.
3. Si cuatro se adelanta a uno y la primera fecha con J es la de cuatro, x≡47 módulo 81. La nueva desigualdad es 24576x+41703≤37179n. Con x=27s+20 y u=16s+11 equivale a 512u+951≤459n.

En los dos primeros casos las cotas implican la misma desigualdad usando n≥1989627 por el prefijo forzado. [TechoFisico.lean](TechoFisico.lean) prueba los tres casos en `Franjas.Fisica.primera`.

### De dónde sale el 951

En las [157 filas previas al adelanto de cuatro](ADELANTO_CUATRO.md) se marcan las entradas a la salida (z,c,t)=(0,11,47) con t=x mod 81. Se usa z=1+p−q y se escribe y=3x+c para z=0, o 3^(z−1)y=x+c para z≥1. A cada fila que conduce a la salida en k pasos, 1≤k≤12, se le asigna k. El control de transición certifica que para entrar en una etapa k<12, incluida la salida, se viene de k+1 con la paridad indicada por la palabra

    010111011100

leída de izquierda a derecha desde 12 hasta 0. Las entradas a la etapa 12 satisfacen y=3x+20. Como n es impar, el techo 2y≤17n da 6x+41≤17n. Si 2x′=3ᵃx+a, la cota Ax+B≤Cn pasa a

    2A x′ + (3ᵃ B − A a) ≤ 3ᵃ C n.

Tras las doce entradas se obtiene la desigualdad del caso 3. También se ve directamente en la identidad 512u+924=54yᵢ₋₁₂ al usar 2yᵢ₋₁₂≤17n−1. El argumento de filas empieza en fecha 21 y puede tomar el sufijo ya empezado. Ahí la etapa es 7 y 192x₂₁+759≤459n se comprueba sustituyendo n=1989627+2²¹t y x₂₁=4537745+3¹⁴t. [CotaFisica.lean](CotaFisica.lean) verifica el cierre, la entrada y la propagación hasta la primera marca. No se afirma que 951 sea la mejor corrección aditiva.

## Una construcción para los dos extremos

Una palabra binaria prescribe las paridades de x antes de cada paso. Fija una sola clase n módulo 2ᴴ. Al añadir el bit de lugar i, Tⁱ aumenta en 3^(pᵢ), impar, por lo que exactamente una opción da la siguiente paridad. En cada prefijo las alturas divididas por n tienden a W=3ᵖ/2ⁱ y a 3^(1−z)W cuando n crece dentro de la clase. Las constantes aditivas son no negativas. Basta que la pendiente izquierda sea al menos 1 y que las dos pendientes estén estrictamente bajo el techo 17/2.

Se usa ahora t=x mod 243. La paridad derecha b=(a+c) mod 2 se obtiene de la ecuación de la fila. La nueva z es z+a−b y el resto pasa a 122(3ᵃt+a) mod 243. Se actualiza c sustituyendo las dos expresiones de T en la ecuación de la fila.

    U = 1101101101011011010
    D = 111010110101101101011011010
    V = 111011100
    F = 10110110110110110011101101101101101001101

Se empieza con U, se concatenan bloques U y D, y se termina con VF. Tras la U inicial se está en (0,7,118). Sus doce impares hacen el resto independiente del origen. U y D desde esa fila vuelven a ella. Sean α=3¹²/2¹⁹, β=3¹⁷/2²⁷, R=17/16 y L=1/β. Los factores de W son α y β, respectivamente.

Para impedir visitas anteriores basta excluir hasta cinco pasos por [la equivalencia entre cinco y quince](PrimerasVisitas.lean) en cada corte. Las primeras 21 entradas están cubiertas por [el prefijo forzado](CortaInversa.lean), pues U seguida de los dos primeros bits de cualquiera de los bloques da n≡1989627 módulo 2²¹. Para los demás sitios se recorren las inversas v↦2v y, cuando v≡2 módulo 3, v↦(2v−1)/3. Hasta j=5 su disponibilidad depende sólo de t.

Una rama de j pasos y peso e tiene ganancia g=3ᵉ/2ʲ. Si la pendiente del sitio es W′, el origen de la rama dividido por n tiende a W′/g. Para cada prefijo no vacío de un bloque se calcula el factor relativo d=3^e/2^l de sus l pasos izquierdos. Para excluir visitantes se exige W>g/d para todas las ramas, incluida la de longitud cero. Para el techo se exige W<17/(2d max(1,3^(1−z))). La tabla da intervalos suficientes de entrada.

| Tramo | W de entrada | Pendiente de salida | Qué se controla |
|---|---|---|---|
| U inicial | 1 | α | Suelo y techo desde (1,1) |
| U posterior | 1<W<R/α | αW | Marco y ausencia de visitas |
| D | L<W<R/β | βW | Marco y ausencia de visitas |
| V sin la última entrada | 1<W<1088/729 | 729W/256 | Marco y ausencia de visitas |
| V completo | 1<W<R | S=729W/512 | Marco y llegada a (0,11,209) |
| F | 262144/177147<S<146028888064/94143178827 | 3²⁶S/2⁴¹ | Marco y fusión equilibrada al final |

[El control en Python](control_rotacion_visita.py) calcula los extremos. [BloquesRotacion.lean](BloquesRotacion.lean) comprueba por cálculo las desigualdades necesarias en los intervalos usados, los coeficientes de ambas trayectorias y los pesos inversos. Durante la construcción c es positiva hasta que F termina en z=1,c=0. Una igualdad física anterior haría irreversible la diferencia de pesos y, si los pesos ya eran iguales, exigiría c=0. Por tanto H=i+41 es la primera fusión, con i al final de V.

### Cómo elegir la salida

Tras el bloque inicial, mientras se quiera seguir, se toma U si W<R/α y D en otro caso. Entonces

    βR/α ≤ W < R,      1 < βR/α < α < L < R/α.

En efecto, una subida se detiene por debajo de R y una bajada deja al menos βR/α. Los intervalos de la tabla se respetan. En la coordenada log(W/(βR/α))/log(α/β) se suma log α / log(α/β) módulo 1. El ángulo es irracional. Una relación multiplicativa entre α y β igualaría por separado los exponentes de 2 y 3, y el determinante 12·27−17·19 vale 1.

La rotación recorre cualquier intervalo abierto con frecuencia igual a su longitud. Para verlo, el principio del palomar aplicado a N+1 múltiplos del ángulo θ da una fracción reducida a/b con |θ−a/b|≤1/b², con denominadores arbitrariamente grandes al variar N por irracionalidad. En cualquier tanda de b términos consecutivos, en el círculo, cada punto está a menos de 1/b de un punto distinto de la rejilla de paso 1/b iniciada en el mismo lugar. El error al contar un intervalo respecto de b veces su longitud queda acotado por una constante, independientemente del inicio. Se agrupan tandas completas, se hace crecer la cantidad de términos y después b. Esto prueba la frecuencia y en particular la densidad en cada cola.

Se permite salir siempre que L<W<R. En efecto, L·729/512=262144/177147 y R·729/512 está estrictamente bajo el extremo superior de F. Tanto U seguida de V como D seguida de V fijan xᵢ≡7355576 módulo 3¹⁵. Los pesos máximos de preimágenes para j de 0 a 15 son

    0, 1, 1, 2, 3, 3, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9.

Con J=1,2,3 la mayor ganancia es 3/2, sólo en j=1. Con J=4,…,15 es 27/16, sólo en j=4. En cada caso la rama de máxima ganancia es única. Así, con W fijo, los cocientes mínimos de las preimágenes en i tienden respectivamente a

    (243/256) W     y     (27/32) W.

El segundo es siempre menor que 1. El primero es menor que 1 exactamente para W<256/243. En cada palabra elegida se toman **después** los levantamientos n suficientemente grandes. Hay un número finito de posiciones y ramas. Las desigualdades estrictas de pendientes se cumplen simultáneamente para todos esos n, sin exigirlas al representante mínimo. La ausencia de visitas anteriores hasta cinco pasos y la equivalencia de cortes para quince aseguran la primera fecha.

Para los presupuestos cortos se eligen W que se acercan a 256/243 por debajo. Como L<256/243<R, la primera razón se acerca a 1. Para los demás se eligen W que se acercan a R por debajo y la segunda razón se acerca a 27R/32=459/512. En ambos casos, dado un umbral menor que el supremo, se elige una palabra cuyo límite lo supere estrictamente y luego un levantamiento que lo supere de hecho. Así se obtienen infinitos orígenes y fechas arbitrariamente grandes.

## Cuánto se pierde al exigir una sola fórmula

Para J entre 4 y 15, sea i la primera visita física, B=2ⁱ, r=n mod B y X=Tⁱr. Se busca una sola j≤min(i,J) y dos enteros m,b con 0<m<r, 0<b≤B que satisfagan, para todo t≥0 entero,

    Tʲ(m+bt) = Tⁱ(r+Bt),
    1000000(m+bt) < Q(r+Bt).

**La garantía universal para Q entero vale si y sólo si Q≥896485.** Este resultado afina la [garantía en diezmilésimas](TAMANO_VISITANTE.md), incluida la condición en t=0.

[TechoFisico.lean](TechoFisico.lean) da además j≤5 y 512·2ʲxᵢ≤459·3ᵃn para la visitante elegida, de peso a. Escribiendo p=pᵢ y b=2ʲ·3^(p−a), de 3ᵖn≤Bxᵢ se obtiene 512b≤459B. El [paso al representante](TransferenciaEscala.lean) da m>0 con Tʲm=X e identidad de órbitas para todo t. La [cota de coste](CostoEscala.lean) aplicada al representante, que conserva el suelo, da

    (3r−i) B m ≤ 3r b r.

* Para i≤72, b/B=3^(p−a)/2^(i−j). Ambos exponentes están entre 0 y 72. Ninguna de esas razones cae en (88/100,459/512]. Como r>25000i, se tiene m/r<(88/100)·75000/74999.
* Para i>72, [la ventana de 60 entradas](LongitudVisita.lean) da r>1000000i. Luego m/r<(459/512)·3000000/2999999<896485/1000000.

Con ello se controlan los dos extremos m/r y b/B. Su combinación da la desigualdad estricta para todo t. [MargenMillones.lean](MargenMillones.lean) formaliza la suficiencia. La necesidad se sigue del supremo físico. En particular, basta la salida de la vuelta 87345 con un levantamiento suficientemente alto.

### Límite para fechas grandes

Fijados el origen y la primera fecha, sea E el mínimo de max(m/r,b/B) entre todas las fórmulas admisibles sin la condición de tamaño Q. Hay finitas elecciones. Ese máximo es el supremo sobre los levantamientos para la fórmula escogida. Para cada J=4,…,15,

    lim sup E = 459/512    cuando la fecha i tiende a infinito.

En efecto, la cota anterior da E≤(459/512)·3r/(3r−i). Para ver que el factor extra tiende uniformemente a 1, se deja variar la longitud ℓ=18+k de las ventanas. Si 2^ℓ>10r, [VentanaVariable.lean](VentanaVariable.lean) demuestra

    i ≤ 21+ℓ+⌊77317·(3/2)^k⌋.

Para cada j con 21≤j<i−ℓ se codifican la fila y ℓ paridades a partir de Tʲr. Las [ventanas de 18 entradas](VentanasVisita.lean) empiezan con capacidad total 77317. La razón de las dos ramas juntas respecto de la fila madre es a lo sumo 3/2, lo que permite la [codificación de longitud variable](VentanaLarga.lean). Por el techo y r>25000i, Tʲr≤10r. Las ℓ paridades fijan ese entero módulo 2^ℓ y por tanto lo determinan entero. Repetir el código repetiría la fila y el sitio del representante antes de la primera fecha, contradiciendo `sinChoque` de [LongitudVisita.lean](LongitudVisita.lean).

Se elige la menor ℓ≥18 con 2^ℓ>10r. Entonces 2^ℓ≤20r y la desigualdad implica i=O(r^γ), γ=log₂(3/2)<1. Como r>25000i, i/r tiende a cero. Para el sentido contrario se toman las salidas con W acercándose a R por debajo. Sus primeras fechas crecen sin límite y cualquier fórmula debe servir en el origen físico.

Por tanto, si el supremo afín global fuese mayor que 459/512, se alcanzaría en una fecha finita. En efecto, cualquier exceso fijo deja sólo un número finito de fechas, y en cada una hay un número finito de restos r. Queda abierto si existe tal exceso.

## Tablas A/B/C/D de Fase 3

En [afirmaciones.db](../../afirmaciones.db) la serie `abc_rotacion_visita` usa las primeras K vueltas, contando la U inicial como primera. Hay un voto por salida admisible L<W<R. Se guarda la fecha i en `fase3clases.resto`. Se comparan los mismos sitios al final de V, siempre la primera fecha para cuatro. La fórmula permite hasta un paso en ese sitio y la regla adicional hasta cuatro. Se exige u/n<Q/10⁶ para todo levantamiento suficientemente alto de la palabra completa.

Para estos cortes enteros no hay igualdad de las razones límite con Q/10⁶. El denominador reducido tiene más de seis factores 2. Se calculan por enteros las partes enteras de un millón de veces las dos razones. A y B cuentan la fórmula a 880000 y a Q, C y D la unión en los dos cortes. Quedan N−C y N−D. Una pregunta pendiente es una salida sin visitante bajo ese límite en la primera fecha de cuatro.

| K | Q | N | A | B | C | D | Quedan a 880000 | Quedan en Q |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|256|896400|111|0|0|21|109|90|2|
|256|896480|111|0|0|21|111|90|0|
|256|1000000|111|0|66|21|111|90|0|
|4096|896400|1735|0|0|280|1727|1455|8|
|4096|896480|1735|0|0|280|1735|1455|0|
|4096|1000000|1735|0|1065|280|1735|1455|0|
|16384|888888|6935|0|0|1102|4259|5833|2676|
|16384|888889|6935|0|0|1102|4260|5833|2675|
|16384|896400|6935|0|0|1102|6906|5833|29|
|16384|896480|6935|0|0|1102|6934|5833|1|
|16384|896482|6935|0|0|1102|6935|5833|0|
|16384|896484|6935|0|0|1102|6935|5833|0|
|16384|896485|6935|0|0|1102|6935|5833|0|
|16384|990000|6935|0|1102|1102|6935|5833|0|
|16384|999900|6935|0|4230|1102|6935|5833|0|
|16384|999999|6935|0|4259|1102|6935|5833|0|
|16384|1000000|6935|0|4260|1102|6935|5833|0|

En las primeras 16384 vueltas, pasar de 888888 a 888889 admite una fecha adicional, i=301995. Allí la preimagen de un paso queda entre 999999 y un millón de millonésimas. El cociente entre los dos límites de tamaño es exactamente 8/9 a favor de cuatro. El corte 896482 cubre las 6935 salidas, pero incluso 896484 falla más adelante. **La primera excepción a 896484 dentro de la rotación ocurre en la vuelta 87345**, en i=1841244, H=1841285 y pᵢ=1161696. Es un cálculo aparte del lote hasta 16384.

### El mismo cruce al incluir el representante mínimo

Para cada una de las 6935 salidas se levantó bit a bit el prefijo hasta i. Para la inversa de un paso se usaron m=(2X−1)/3 y b=2·3^(pᵢ−1). Para la de cuatro se usaron m=(16X−23)/27 y b=16·3^(pᵢ−3). **En las dos ramas se comprueba ⌊10⁶m/r⌋=⌊10⁶b/B⌋ en cada fecha**. Cuando el corte acepta la pendiente, acepta también el término inicial y con él todos los levantamientos. Cuando la rechaza, ninguna fórmula puede mejorar la pendiente mínima por la lista de ganancias y la ausencia de igualdad con el corte. Esto da las mismas 36 filas al pedir validez para todo t≥0. El cotejo es finito.

### Qué frecuencia queda sin resolver

En esta población, la frecuencia límite condicionada a poder salir se expresa con

    Φ(s) = 0 si s≤L,     log(s/L)/log(R/L) si L<s<R,     1 si s≥R.

Para una fracción permitida v entre 0 y 1, la fórmula cubre Φ(256v/243) y la unión Φ(32v/27). Queda 1−Φ(32v/27). Se sigue de la uniformidad en la coordenada logarítmica. Un extremo exacto afecta a lo sumo a una vuelta. Por ejemplo, al permitir cualquier visitante menor que n, uno cubre aproximadamente el 61,43 % de las salidas. El 38,57 % restante requiere cuatro en esa fecha. Con 896484 millonésimas, el porcentaje pendiente incluso con cuatro tiende a aproximadamente 0,001896 %.

El contraste con el censo es importante. En `abc_tamano_cuatro`, para H=256 y Q=10000 **diezmilésimas**, de 7841782021137826515 clases hay 1022973131481855 que cuatro cubre sin uno. Allí se cuentan clases de fusión y se pide el certificado en todo levantamiento. La rotación da un voto por fecha construida y estudia levantamientos suficientemente altos. Sus frecuencias no se extrapolan al censo ni a los enteros.

### Reproducción y alcance

Desde esta carpeta, con la base del laboratorio disponible,

```bash
python3 -B control_rotacion_visita.py --indices 256 4096 16384 --salida rotacion_20261214.jsonl
```

El [lote](rotacion_20261214.jsonl) tiene 36 puntos y 33 cruces. El [control](control_rotacion_visita.py) compara potencias enteras con intervalos redondeados hacia fuera sobre una rejilla de paso 2⁻⁹⁶. Comprueba cada decisión frente a sus fronteras y vuelve a usar potencias enteras en la primera excepción. La [evidencia](evidencia_rotacion_visita.txt) incluye pruebas físicas directas para i=2445,3499,24728, con n igual al resto de la palabra más 2ᴴ. En el último caso la preimagen mínima de un paso supera el 99,9981 % del origen.

En Lean 4.32.2, tras [MargenVisita](MargenVisita.lean) se compilan [CotaFisica](CotaFisica.lean) y [TechoFisico](TechoFisico.lean). [BloquesRotacion](BloquesRotacion.lean) se compila por separado. Los `#print axioms` de `Franjas.Fisica.cierre`, `Rotacion.bloques` y `Rotacion.sitio` no dan axiomas. Los de `hasta`, `deCuatro` y `primera` sólo dan propext, Classical.choice y Quot.sound. Tras TechoFisico se compila MargenMillones, y tras LongitudVisita se compila VentanaVariable. En estos dos archivos la tabla de pendientes cortas se verifica sin axiomas y los demás resultados impresos usan a lo sumo los tres anteriores. Las cotas superiores física y afín en millonésimas y la desigualdad de la ventana variable están formalizadas. El paso a las familias infinitas, la optimalidad a partir de la rotación, el límite superior y la ley de frecuencias son pruebas escritas.
