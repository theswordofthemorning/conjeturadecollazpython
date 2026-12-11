# Cobertura de visitas antes del primer descenso

En la progresión de −5 con cuatro divisiones, **todos** reciben visita antes del descenso. El **99,9532 %** localiza la primera visita. En la rampa de −1 hay clases enteras con visita garantizada y también candidatos que llegan a su primer descenso sin haber recibido visita de ningún menor. Para quienes sobreviven a los t impares iniciales, la fracción que recibe visita después y antes de descender tiende a uno, con error O(1/√t). Esto deja abierta la cobertura de un posible entero positivo sin descenso.

## Qué se cuenta

Usamos el atajo T(n)=n/2 en pares y (3n+1)/2 en impares, sobre m≥2. O y E denotan la paridad **de salida**. D es el primer j≥1 con Tʲ(m)<m, o ∞. H es el primer j≥0 con Tʲ(m)=Tʰ(a) para algún 1≤a<m y h≥0. Por ello H≤D cuando D es finito. «Antes» significa j<D. Una visita equilibrada exige h=j e igual número de salidas impares. Todo encuentro se propaga hacia delante. La densidad es natural en la progresión especificada, primero a parámetros fijos. Una enumeración de clases es exacta a su módulo. Las cotas en densidad incluyen la justificación para quitar el tope al reloj h.

## Una partición que cubre todos los positivos

La [primera intersección de cada pareja](PRIMERAS_INTERSECCIONES.md) describe la estructura común a las visitas, con relojes independientes y conteo exhaustivo en un rango.

En las rampas de unidades próximas a 1 en módulo ternario, [los dos menores orígenes](DOS_ORIGENES_EN_LA_RAMPA.md) son x y (4x−1)/3 en una fracción que tiende a uno a longitud fija. Cada una de esas clases todavía contiene una subprogresión infinita visitada por un menor.

Cada progresión aritmética positiva contiene una [subprogresión con visitante menor de 3 módulo 24](PRESUPUESTO_INVERSO_UNIFORME.md), incluidos ambos restos pendientes.

El 1 es la base. Para cada m>1 basta encontrar en su órbita un valor por el que pase la órbita de algún a con 1≤a<m. Los dos pueden llegar al sitio en tiempos distintos. Si m fuera el menor entero que nunca llega a 1, tal a llegaría a 1 y desde el encuentro m compartiría su futuro. El primer descenso ya cuenta como un encuentro, tomando por a el propio valor inferior.

| Clase disjunta de m>1 | Testigo o condición que queda por demostrar |
|---|---|
| Par | En un paso llega a m/2<m. |
| 4k+1, k≥1 | En dos pasos llega a 3k+1<m, pasando por 6k+2. |
| 12k+11, k≥0 | El menor 8k+7 llega a m en un paso. La visita ya está en el sitio inicial de m. |
| 12k+3 o 12k+7, k≥0 | Para cada miembro se busca una visita de un menor, incluido el descenso. Los criterios más finos de esta nota ya cubren parte de estos dos restos. |

Todo impar distinto de 1 que queda después del caso 4k+1 termina en 3 módulo 4 y pertenece a uno de los restos 3, 7 u 11 módulo 12. Por tanto las tres reglas elementales dan un encuentro en diez de los doce restos. La convergencia de todos los positivos equivale exactamente a la existencia de una visita para **cada** miembro de los otros dos. En sentido inverso, si todos llegan a 1, éste es un sitio común con el origen menor a=1. La reducción y su inducción están [formalizadas en Lean](VicunasCoberturaUniversal.lean).

Exigir la visita **antes** del primer descenso excluiría casos que ya cumplen la inducción. Por ejemplo, 3 recorre 3,5,8,4,2. Sus únicos orígenes menores, 1 y 2, recorren el ciclo 1,2. El primer encuentro se produce en 2, justamente cuando 3 desciende. La exigencia universal permite que el tiempo y el visitante dependan de m.

## Mapa de familias

Las nueve filas siguientes describen familias y subfamilias con hipótesis que pueden solaparse. La partición anterior permite situar sus certificados y saber qué queda abierto. Como referencia transversal, para todo m≡2 mod 3 el menor (2m−1)/3 llega al sitio inicial en un paso. Otra organización posible concentra toda la cuestión de convergencia en [una sola progresión suficiente](UNA_PROGRESION_SUFICIENTE.md).

| Palabra inicial y condición ternaria | Qué vale para cada miembro | Qué vale en densidad y qué sigue abierto |
|---|---|---|
| (OOE)ᵇ EEEEE. m=8ᵇu−5, 9ᵇu≡5 mod 32, todo m mod 3 | Para b≥30 la primera visita equilibrada es J=3b+5<D. Llegan exactamente m−d con d=13,14,15,30,31,33,35 a igual reloj y peso. | Para b≥300 la primera absoluta puede adelantarse. Los intervalos por resto están debajo. Prueba escrita, enumeración finita y Lean para las identidades de encuentro. [Quinta división](QUINTA_DIVISION.md) |
| (OOE)ᵇ EEEEO. 9ᵇu≡21 mod 32, todo m mod 3 | Para b≥300 el primer sitio equilibrado también es J<D. Llegan m+5−2ᵇ y m+5−2^(b+1). El menor desplazamiento equilibrado crece sin cota con b. | Para un radio de 299996, la densidad de visitas desde ese radio hasta J es cero, aun con reloj libre. Mismas cotas para H que en la salida E. Prueba escrita, criterio finito y Lean para los dos testigos. [Salidas del ciclo](SALIDAS_DEL_CICLO.md) |
| Oᵗ, m=2ᵗu−1, 3∣m, t≥1. La rampa puede continuar. | D>t. Un múltiplo de tres carece de antepasadas positivas menores en el sitio inicial. | P(H>t) entre 97,0279 y 97,8313 %. En el paso uno entra entre 2,1687 y 2,6530 %. Los pasos 2 a t suman ≤0,3191 puntos. Prueba escrita con cotas de colas y conteos racionales. [Rampas sin tope](../revision20261209/RAMPAS_SIN_TOPE.md) |
| Oᵗ EE, u impar, 3ᵗu≡1 mod 4, t≥4, cualquier m mod 3 | (m−1)/2 llega en t+1 pasos al sitio t+2<D. También llega m−1 en t+2 con igual peso. La primera división conserva a todos los supervivientes de la subida. | Con 3∣m, P(H=t+2) entre 97,0279 y 97,8313 %. Identidad general en Lean y prueba escrita del porcentaje. [Dos divisiones](../revision20261209/DESPUES_DE_LA_RAMPA.md) |
| Oᵗ EO, 3∣m, t≥2, u impar, 3ᵗu≡3 mod 4 | El sitio t+2 está por encima de m. El paso t+1 añade cero primeras visitas. Las dos clases explícitas de la sección siguiente tienen visita posterior garantizada si t es suficientemente grande. | P(H=t+2) entre 7,7265 y 9,7697 %. P(H>t+2) entre 87,3048 y 89,3479 %. Prueba escrita y censo con resto acotado. [Una división](../revision20261209/UNA_DIVISION.md) |
| Oᵗ E Oᴸ, t≥2, L≥1 fijo, 3∣m para las densidades | Alcanzar el sitio h de la segunda subida cuesta ≥v₃(m)+t+h+1 impares al visitante, 1≤h≤L. La cota individual admite v₃(m)=0. | P(t+2<H≤t+1+L)≤7(4/(3√3))ᵗ. Para t≥32, ≥87,1428 % sobrevive a la subida completa. La cota es uniforme en L. Prueba escrita. [Segunda subida](../revision20261209/SEGUNDA_SUBIDA.md) |
| Oᵗ EO, t≥3, sectores 3^(t−2)u≡3 o 7 mod 8, cualquier resto ternario | En cada sector se construye una clase completa donde m−4 llega equilibradamente antes de D, incluidos los primeros representantes. | En cada sector la densidad de visita del cuarto es ≥2^(−21t), y ≤min(1,3 exp(−9t/800)) desde t=100. Prueba constructiva, cotas escritas y certificados finitos. Queda abierta la tasa exacta. [Visita construida](VISITA_CONSTRUIDA.md) |
| Fases m=2ᵗu−c, c=1,5,17, t múltiplo de 1,3,11 respectivamente, todo m mod 3 | La fase impone el prefijo del modelo negativo y un margen de altura tras t. La lista de visitantes es una conclusión poblacional. | Con probabilidad →1 los visitantes entre las distancias 1–12 son respectivamente {1,2,3,5,7,10,11}, {2,4,5,8,9}, {4,6,8}. Entre 1–1000 las cuentas típicas son 349,308,347. Prueba escrita de transferencia y censo exacto del modelo. Para c=5 el error del patrón es Θ(1/√b), t=3b. [Cuencas](CUENCAS_Y_VECINOS.md) y [doce vecinos](DOCE_VECINOS_ANTES_DEL_DESCENSO.md) |
| Oᵗ EO seguido de E hasta D. u≡3^(−t−1) mod 2^(D−t). Filas (t,u mod 3)=(18,1),(19,2),(150,1) y (t,u mod 9)=(150,8). | Las palabras imponen una cita equilibrada de m−4 en J=30,31,230,230 respectivamente. El descenso de pendiente es D=31,32,240,240. Para el descenso físico se aplica el criterio de tamaño de la ficha. | La primera visita **absoluta** es la del cuarto en J en fracciones ≥15785097/20971520, 7886903/10485760, 14722443/20971520 y 110831559/190840832. En la cuarta fila se certifica además unicidad en J. Otra cota en esa fila da ≥71,4387 % con exactamente un menor hasta 239 y once hasta 240. Prueba escrita, dos recuentos enteros, Lean parcial. La prioridad absoluta del cuarto para t sin cota sigue abierta. [Rampas largas](RAMPAS_LARGAS_DEL_CUARTO.md) y [salto a once](SALTO_DE_UNO_A_ONCE.md) |

Con más salidas O intercaladas hay siete longitudes adicionales verificadas, t=172,176,203,204,401,473,540, cada una con su progresión binaria y su resto u mod 9. En 176 y 401 se certifica que m−4 es el único menor hasta D excluido en una fracción positiva. En 540 otro menor comparte la primera cita. El detalle de cada denominador, fecha y fracción está en la [tabla de las siete progresiones](PRIMERAS_VISITAS_CON_VARIAS_SUBIDAS.md).

En las dos ramas de −5, sea pᵦ la fracción con H=J. Para b≥300 dista menos de una millonésima de su límite. Los intervalos para el límite son [86,3966 %, 88,4418 %] si m≡0 mod 3, [55,3082 %, 57,3756 %] si m≡1, y {0} si m≡2. Para los tres restos equiprobables es [47,2349 %, 48,6058 %]. La propiedad más amplia H≤18 o H=J tiene densidad ≥99,9532 % en la progresión binaria. La cobertura H≤J<D es del 100 %. [Cálculo del límite y fechas](LIMITE_QUINTA_DIVISION.md)

## Después de los t impares

En m=2ᵗu−1, al cabo de t pasos el vecino m−1 está en x=3^(t−1)u−1 con t−1 impares y m está en 3x+2 con t impares. Desde ese punto la pareja tiene el desfase fijo (1,2). Para los u positivos libres, x es uniforme módulo cualquier potencia de dos, también al exigir 3∣m. En la cima Tᵗ(m)=(3/2)ᵗ(m+1)−1≥(3/2)ᵗm. Cada paso conserva al menos la mitad. Hay por tanto h=⌊t log₂(3/2)⌋ pasos adicionales aún por encima o a la altura de m. La cota de fusión da P(m−1 no se reúne equilibradamente antes de D)≤C/√t, con C absoluta. Una reunión anterior a la cima sería imposible porque en la cima los pesos difieren. [Cota de Cigarras para el estado (g,d)](CIGARRAS_ORDEN_DE_LA_COLA.md)

Exigir longitud inicial exacta o fijar uno de los dos sectores cuesta un factor constante, independiente de t, pues se fijan a lo sumo tres bits adicionales en u. La supervivencia H>t tiene densidad ≥0,970279 también en cada una de esas clases binarias con 3∣m. La descripción ternaria de las primeras visitas y el control de los relojes largos justifican la última afirmación. Al dividir la cota de fallo por la proporción superviviente, se obtiene

    P(t < H < D | H>t, 3∣m, Oᵗ) ≥ 1 − C′/√t.

Vale también con longitud exacta y en cada sector para t≥2. Se toma primero densidad a t fijo. La demostración sólo usa una cota superior para el fallo. El orden exacto del fallo de **todos** los menores queda abierto. [Supervivencia en clases binarias](../revision20261209/RAMPAS_SIN_TOPE.md)

**Clases con garantía individual.** Entre las rampas de longitud exacta, la rama EE tiene peso 1/2, incluso con 3∣m. En la rama EO hay además dos clases cortas. La igualdad de un recorrido en un representante se traslada a todos los x de su clase porque fija las paridades y coincide el coeficiente afín, incluida la ventaja inicial de un impar del candidato.

| Sector | Condición en x=3^(t−1)u−1 | Pasos adicionales | Cotejo en el representante, (sitio, pesos del vecino y candidato) | Densidad dentro del sector | Desde |
|---:|---|---:|---|---:|---:|
| 3 | x≡184 mod 256 | 8 | (20,3,2) desde 184 y 554 | 1/32 | t≥14 |
| 7 | x≡236 mod 512 | 9 | (38,4,3) desde 236 y 710 | 1/64 | t≥16 |

Lean verifica la igualdad de sitio y peso para todo representante de cada clase y las dos desigualdades de altura. [Certificado de las dos clases](VicunasCobertura.lean)

El sitio equilibrado se alcanza antes de D porque (3/2)¹⁴>2⁸ y (3/2)¹⁶>2⁹. Los sectores corresponden a x≡0,4 mod 8. El teorema chino conserva las proporciones al imponer cualquier progresión ternaria compatible. Así, para cada t≥16 hay certificados individuales que cubren al menos 3/128 de la rama EO, además de toda la rama EE. Al enumerar los 20 bits de x, se reúnen el vecino y el candidato en 16490/131072 clases del sector 3 y 13687/131072 del sector 7. Para t≥35 se cumple (3/2)ᵗ>2²⁰. Junto a la rama EE, esto da **292321/524288, más del 55,75 %**, de todas las rampas de longitud inicial exacta con visita individual garantizada antes del descenso.

Más generalmente, dado ε>0, se puede elegir un h fijo con C/√h suficientemente pequeño en ambos sectores. La lista finita de residuos x mod 2ʰ que se funden en h pasos cubre al menos 1−ε de cada sector. La **misma lista en la coordenada x** garantiza visita para todo miembro en cuanto (3/2)ᵗ≥2ʰ. El tamaño del módulo depende de la tolerancia pedida. Este argumento explica cómo una cobertura arbitrariamente próxima al 100 % es compatible con las progresiones excepcionales de abajo.

## Qué descartan las clases a plazo fijo

Sea Rₖ la densidad de las clases que siguen abiertas para el siguiente certificado. Primero se descarta el descenso en los sitios 1,…,k. Se admiten visitas con hasta cuatro impares en el camino del visitante a cualquier sitio 0,…,k. Además se admiten visitas equilibradas hasta e=min(k,20). Un candidato descartado por ambos motivos ya está cubierto por descenso. Entre los que sobreviven a Terras, cualquier visita detectada llega estrictamente antes de D. Denominador 81·2ᵏ para todas las filas, m≥2, sin condición ternaria adicional.

| k | Terras solo, % de todos | Rₖ, % de todos | Fracción del resto de Terras que quitan las visitas |
|---:|---:|---:|---:|
| 10 | 6,250000 | 2,440201 | 60,957 % |
| 15 | 3,952026 | 1,427318 | 63,884 % |
| 20 | 2,606201 | 0,906735 | 65,209 % |
| 25 | 1,708156 | 0,586068 | 65,690 % |
| 30 | 1,189418 | 0,397845 | 66,551 % |
| 35 | 0,767879 | 0,277384 | 63,877 % |
| 40 | 0,582334 | 0,204986 | 64,799 % |
| 60 | 0,192219 | 0,063710 | 66,856 % |
| 80 | 0,066440 | 0,022537 | 66,079 % |

Para k=10,15,20 quedan exactamente 2024,37884,770132 clases en la intersección de los restos de los tres criterios. Al restringir a múltiplos de tres quedan 1242,23247,472581 con denominador 27·2ᵏ. Para verificar el equilibrio basta mirar el último sitio e, por propagación. Escribiendo 2ᵉTᵉ=3ˢm+B, un origen menor existe precisamente si otra palabra del mismo peso y largo tiene B′>B y B′≡B mod 3ˢ. La legalidad asegura que al retroceder desde un entero positivo todos los padres son positivos. El resto del censo usa las mejores ganancias por residuo para el presupuesto cuatro. Se verificaron los bordes físicos hasta 2053 y todos los sitios hasta 80. Un segundo cálculo recorre las 6912 clases de un período pequeño con árboles inversos literales, incluidos los primeros representantes. Los conteos enteros y la orden de reproducción están en la [salida del censo](evidencia_censar_cobertura_visitas.txt) y el [programa](censar_cobertura_visitas.py).

Si D(k) admite cualquier prueba de visita antes del descenso sin exigir que la cita llegue en k, la tabla da **D(k)≤Rₖ**. El censo decide exactamente los certificados descritos. Para el criterio con fecha límite k, aun admitiendo cualquier reloj del visitante, el resto verdadero P(H>k) y Terras tienen el mismo orden ρᵏ/(k+1)^(3/2), ρ=2^(H₂(log₃2)−1), H₂ entropía binaria. En efecto el teorema 1 da ambas cotas para H; su §2 da la superior para Terras y H≤D da la inferior. Las visitas mejoran la fracción cubierta a plazos concretos. Para la variante sin límite de cita, hay una cota inferior positiva a cada k, la densidad de H=D>k con D finito, por el teorema 5 de la otra fuente. Aquí queda sin determinar la tasa de esa variante. [Weaver 178, teorema 1 y §2](https://rstation.ai/problems/collatz/papers/178/v1) y [Weaver 177, teorema 5](https://rstation.ai/problems/collatz/papers/177/v1)

Para candidatos individuales, el [test en el penúltimo sitio](PENULTIMO_Y_GANANCIA.md) usa un plazo logarítmico en m y un presupuesto de un impar por bit del blanco. Hasta X quedan O(X^(δ−ε)) casos con plazo abierto o visita real omitida, para algún ε>0 y δ=H₂(log₃2). El resultado usa la multiplicidad polinómica del penúltimo sitio y la compresión de dos ventanas de Weaver. De 65 535 candidatos se contaron 256 visitas omitidas con plazo cerrado y 2517 plazos abiertos. El mismo sitio puede ser el penúltimo de un número arbitrariamente grande de candidatos con rampas largas y 3∣m. El [umbral dos](UMBRAL_DOS_EN_EL_PENULTIMO.md) da una biyección exacta a presupuesto fijo. Para la [ley de las rampas sin visita](LEY_DE_RAMPAS_SIN_VISITA.md), el error de muestra es o(X^δ/√log X), uniforme en la longitud inicial exigida y en una clase ternaria prescrita del origen. Sigue faltando probar que la densidad sea positiva para toda longitud.

Hay un censo distinto **condicional a (OOE)ᵇ**, para b≥60L+4 y L pasos adicionales. Todas sus 2ᴸ extensiones superan Terras hasta 3b+L. El criterio equilibrado completo deja 491/1024, 10980/32768 y 266907/1048576 para L=10,15,20. En L=20 alcanza 653532 clases mediante el ciclo de cinco y otras 128137 únicamente mediante la raíz uno. Se reproduce con `python3 -B depuracion/revision20261210/salidas_del_ciclo.py --hasta 20`. [Prueba del criterio, incluido el margen de altura](SALIDAS_DEL_CICLO.md)

## Obstrucción y límite del argumento

Para todo K,J≥1 y todo plazo fijo N, elíjase t≥max(K,N). En m≡−1 mod 2ᵗ todos los primeros t pasos son impares. Ningún menor puede visitarlos equilibradamente, pues sólo una palabra de reloj j tiene j impares. Para relojes arbitrarios, la proporción que sí tiene visita hasta t condicionada a v₃(m)=v es sumable en v. Escogiendo v≥J suficientemente grande quedan enteros con 3ᴶ∣m, D>N y H>N, incluso en densidad positiva dentro de la progresión seleccionada. En particular, un único plazo para todos los representantes de un módulo fijo no cierra la rampa. [Suma por valoración](../revision20261209/VISITAS_POR_VALORACION.md)

Para el **descenso efectivo**, hay una obstrucción más fuerte verificada en t=2048 y 4096, con D=3248 y 6494 respectivamente. Póngase s=t+1, j=⌊log₂3ˢ⌋, a=j−t y p=2^(j+1−t). Se toma u≡3⁻ˢ mod p. La trayectoria hace Oᵗ EO y luego divisiones hasta j+1. En j el sitio es y=(3ˢu−1)/2ᵃ, con y≡−2⁻ᵃ mod 3ˢ. Entre todas las palabras legales de hasta s impares, el máximo de ganancia en ese residuo es 3ˢ/2ʲ y su única palabra tiene (reloj,peso,aditivo)=(j,s,3ˢ−2ᵗ). Es la palabra del propio candidato. Otra visita equilibrada anterior se propagaría hasta j y daría otra palabra del mismo máximo. El [algoritmo por grados](MAXIMO_INVERSO_POR_GRADOS.md) y el censo adjunto certifican esas dos igualdades de enteros. Un segundo cálculo busca directamente el primer cruce estricto: su ganancia estaría en (P,3P/2], con P=3ˢ/2ʲ, y todos sus prefijos directos tienen ganancia ≥1. A peso r esto acota su aditivo por r·3ʳ/3. Recorriendo ese intervalo por congruencias y restando los monomios en orden de valoración se recupera sólo el empate del candidato.

Fijando además u≡p+(3⁻ˢ mod p) módulo 2p se tiene u>p. Antes de j+1 todas las pendientes son ≥1; en el paso siguiente la desigualdad (2^(j+1)−3ˢ)u>p−1 da el descenso físico. Por tanto **cada miembro** de esta progresión llega a su primer descenso sin visita equilibrada. Se puede añadir 3ᴶ∣m para cualquier J por el teorema chino. Esto alcanza cualquier precisión inicial K≤4096. La extensión a **todo** K hasta D(m), o a cualquier reloj con t arbitrariamente grande en esta familia, queda abierta. En la población sin prescribir rampa, Weaver 177 sí da H=D con D arbitrariamente grande.

En estas dos progresiones se ha certificado además un coste individual para cualquier reloj: si algún menor visita antes de D, lleva estrictamente más impares que el candidato hasta el sitio de encuentro. Se usa la separación entre pendientes de distintos pesos. La conclusión también se deduce de la [coincidencia del mínimo y la máxima ganancia hasta 4097 impares](GANANCIA_ANTES_DEL_DESCENSO.md), válida para todo blanco. [Prueba y umbrales enteros](ANTEPASADAS_ORDENADAS.md)

En estas progresiones, una visita cuya menor fuente tiene ganancia inferior a la del candidato requeriría un [desfase de pesos impares](DESFASE_EN_LA_FUSION.md) superior a 2,52·10⁴⁴ en t=2048 y a 2,75·10⁹¹ en t=4096. La cota procede del producto físico en la llegada de esa fuente. Una llegada de mayor ganancia puede ocurrir con menos impares; su propia ganancia certifica un visitante menor.

**Sin visita a ningún reloj en una fracción positiva.** En esas dos progresiones, al exigir 3∣m, las fracciones con H=D son respectivamente ≥11787607/20971520 y ≥18861791/33554432. Por promedio, al fijar cualquier precisión ternaria adicional queda al menos un residuo con esa proporción de supervivientes. El residuo puede depender de la precisión. En particular para t=4096 al menos **56,2125 %** llega al descenso 6494 sin visita previa de ningún entero menor. El denominador es la progresión binaria indicada con 3∣m, mucho más estrecha que toda la rampa Oᵗ.

Para verlo, obsérvese el último sitio j antes del descenso. De nuevo P=3ˢ/2ʲ. Ninguna palabra hasta grado s tiene ganancia mayor que P y hay un único empate. A un número fijo de pasos, toda palabra de ganancia <P termina dando un origen ≥m al crecer m dentro de la progresión. Si una palabra supera P con más impares, se corta al tomar su padre impar número s. El prefijo tiene longitud j+ℓ, ℓ≥0, y ganancia P/2^ℓ. En la referencia de destino −2⁻ᵃ el extremo de ese prefijo es −v, un entero impar negativo. Para el destino físico el mismo extremo es 2^(t+ℓ)u−v. La identidad afín inversa da

    0 < v ≤ (2ᵗ/3ˢ + s/3)·2^ℓ < (s/3+1/1024)·2^ℓ.

En efecto, en la identidad para Gv cada padre impar aporta un tercio de la ganancia que lleva acumulada. Cada ganancia de prefijo es ≤P por el máximo hasta s. Para un ℓ y v dados hay a lo sumo una palabra, con aditivo 3ˢv−2^(t+ℓ). Sus primeras t+ℓ salidas directas se leen en −v. Si la magnitud termina ese tramo en z y quedan r impares, basta decidir en a pasos si el aditivo 3ʳz−1 es legal. El programa recorre las magnitudes y comprueba en cada caso la entrada en uno de tres ciclos antes del corte. Coteja además el aditivo completo para ℓ<3 y para **todos** los prefijos aceptados.

Queda un trit fijado por 3∣m. Para el resto del extremo 2^(t+ℓ)u−v módulo tres, la suma de ganancias cuadradas hasta el siguiente padre impar es 0, 3/5 o 12/5 según el resto sea 0,1 o 2. Esto se obtiene sumando 9/4ᵉ sobre e≥1 con 2ᵉx≡1 mod 3. Después los trits son uniformes. La cota cuadrática para el primer cruce da, por prefijo, esta masa dividida por 4^ℓ. Sea A=s/3+1/1024. Hay a lo sumo A·2^(ℓ−1)+1 extremos impares por longitud. Desde ℓ=L la cola total es ≤(12/5)(A/2ᴸ+4/(3·4ᴸ)). El censo exacto anterior a L suma 2493777/10485760 para (t,L)=(2048,13) y 7980111/33554432 para (4096,14). Restar esa masa y la cola da las dos fracciones anunciadas. La eliminación de relojes físicos arbitrariamente largos se hace a t fijo por la cota de imagen, aplicada al sitio j, inyectivo en u. [Cotejo de la frontera](cotejar_frontera_cobertura.py), [cota del cruce](../revision20261209/ANTEPASADOS_POR_FACTOR.md) y [transferencia a todos los relojes](../revision20261209/VISITAS_SIN_TOPE.md)

Para extender esta construcción basta encontrar una sucesión no acotada de t con el mismo empate único en el residuo −2⁻ᵃ mod 3ˢ. Eso daría la obstrucción equilibrada pedida para cada K. Si además la suma de la frontera y su cola es <1 en una clase ternaria compatible, se obtiene ausencia absoluta en densidad positiva para esas longitudes. Tanto el residuo como el umbral P cambian con t. La coincidencia de las cuentas cortas en dos longitudes deja abierta esa sucesión.

Una solución universal puede usar plazos que dependan de m. Tendría que enlazar la profundidad necesaria para la visita o el descenso con el tamaño del representante, o bien controlar en cada octava los candidatos que sobreviven hasta esa profundidad con fuerza suficiente para excluir al último. La densidad cero por sí sola permite enteros excepcionales. El vínculo t≤log₂(m+1) sólo controla la rampa inicial. La [cota por tamaño de Ocelotas](../cst20260930/PLAZO_UNIFORME.md) cubre su rango finito. Si para todo m≥2 sin descenso se demostrara que visita la órbita de algún a<m, la inducción fuerte daría Collatz: tanto un descenso como un encuentro con una órbita ya convergente fuerzan la convergencia de m. Recíprocamente la convergencia implica descenso para m≥2.

## Excepciones individuales

Las letras se refieren al complemento de la **propiedad puntual** especificada. (a) significa vacío por prueba, (b) no vacío con ejemplo, (c) queda abierto. Una cota para una densidad no asigna por sí sola una fecha a cada entero.

| Propiedad puntual | Excepción o testigo |
|---|---|
| En −5 con cuatro divisiones, hay visita en o antes de J | **(a)** en las dos quintas salidas por sus testigos explícitos. |
| En cada quinta salida, la primera es J | **(b)**. Para b=300, m=8³⁰⁰u−5. En la quinta E tómese u=1253,261,37 para los restos de m 0,1,2; en la quinta O tómese u=2549,117,85. En el resto 0 se tiene m=81k+60 y 64k+47 llega a 2m+1, que alcanza la órbita antes de J. En el resto 1, m≡4 mod 9 y (8m−5)/9 llega al propio m en tres pasos. En el resto 2 llega (2m−1)/3 en uno. Para este último resto, la propiedad H=0 tiene excepción **(a)**. |
| En −5, H≤18 o H=J | **(c)** para una primera visita estrictamente entre 18 y J. El margen 468 por millón es una cota superior. También queda **(c)** si algún miembro de la quinta O admite visita desequilibrada desde distancias ≤299996 hasta J; el conjunto tiene densidad cero. |
| En −1 con 3∣m, la rampa sobrevive, o el sitio uno sobrevive | **(b)** m=111, H=1 desde a=27 en 26 pasos. A la propiedad contraria «hay visita en la rampa» escapa m=495. Para la llegada nueva después del primer sitio dentro de la rampa, un ejemplo con H=2 es m=22239. |
| En la rama EE hay visita hasta t+2; la primera es t+2 | Respectivamente **(a)** para t≥4 y **(b)**. m=3135 tiene t=6 y H=1. m=15 tiene t=4 y H=6, ejemplo de primera en la segunda división. |
| En la rama EO la primera llega en t+2, o se sobrevive a ese paso | Ambas tienen excepciones **(b)**. m=687 llega sin visita al descenso D=8. m=159 tiene t=5, D=21 y H=7 desde a=27 en 41 pasos. |
| En la segunda subida se sobrevive a todos los sitios, o hay una primera llegada en los sitios 2,…,L | La supervivencia tiene excepción **(b)** incluso para t≥32 y cualquier L, por el traslado del 111 descrito debajo. La propiedad de llegada tardía falla **(b)** en esos mismos ejemplos, que ya recibieron visita en el paso uno. Que exista una primera llegada en 2,…,L para t≥32 y L≥2 queda **(c)** aquí. Para L=1 ese intervalo es vacío. |
| Alguien visita antes de D después de sobrevivir a la rampa, o específicamente visita m−4 | **(b)**. m=495 y m=687 tienen t=4 en los sectores 7 y 3 respectivamente, y H=D=27,8. m=28671 tiene t=12 y H=D=75. En las dos progresiones de t=2048,4096 se demuestra existencia en densidad positiva sin identificar el primer entero sin visita absoluta. Para el cuarto específicamente hay ejemplos explícitos en t=512 y 4096: u=19 en el sector 3 y u=7 en el sector 7. Sus cuatro órbitas completas evitan el tramo anterior al descenso. La garantía dentro de cada clase construida tiene excepción **(a)**. |
| Se realiza el patrón típico de las fases 1,5,17 | **(b)** para cada fase. En m=15 (t=4) las distancias hasta 12 son {1,2,4,6,8}; en m=507 (t=9) y m=2031 (t=11) no llega ninguno de los doce. Para el recuento hasta 1000, m=4095, 4091, 2031 tienen respectivamente 6, 0 y 0 visitantes en ese radio. Para c=5 se demuestra, además, masa positiva para los siete patrones excepcionales a b suficientemente grande. |
| El cuarto es el primer visitante absoluto en las cuatro progresiones de rampas largas, o se cumple el conteo 0,1,11 | **(b)** en cada una mediante los enteros explícitos por congruencias que se dan debajo. La misma construcción da excepciones en las siete longitudes adicionales. |

**Cómo obtener un entero excepcional de las progresiones largas.** Sea m≡A mod 2ᴺ la clase binaria de la fila, con 0≤A<2ᴺ. Su restricción ternaria fija m mod 3 o mod 9. Para los múltiplos de tres use la fila compatible de la tabla siguiente, tomando m₀=111 si sólo se exige m≡0 mod 3. Para m≡7 mod 9 use la última. En los demás restos no divisibles por tres sirven los dos testigos directos que se indican después.

| m₀ | a₀ | sitio j | reloj h | impares r de a₀ | sitio común |
|---:|---:|---:|---:|---:|---:|
| 81 | 27 | 1 | 55 | 36 | 122 |
| 111 | 27 | 1 | 26 | 18 | 167 |
| 2247 | 1819 | 1 | 53 | 34 | 3371 |
| 205 | 169 | 0 | 14 | 9 | 205 |

Defina k₀=((m₀−A)·(2ᴺ)⁻¹ mod 3ʳ), tomando el residuo entre 0 y 3ʳ−1, y m=A+2ᴺ(k₀+3ʳ). Esta fórmula da un entero concreto de cada fila. La imagen Tʲ(m) tiene el mismo resto módulo 3ʳ que la de m₀. La palabra del visitante da a=a₀+2ʰ(Tʲ(m)−Tʲ(m₀))/3ʳ. Su pendiente directa supera la de la palabra de m; por tanto para m≥m₀ se cumple 0<a<m. En los restos m≡2 mod 3 y m≡4 mod 9 bastan, respectivamente, (2m−1)/3 y (8m−5)/9 como antes. Para m≡1 mod 9 también sirve la palabra 55→91 de 12 pasos, 8 impares, usando m₀=91, a₀=55 y j=0. Para una segunda subida de cualquier longitud y t≥32 se toma la clase binaria de Oᵗ E Oᴸ y m₀=111. Si N fuese pequeño, se puede sumar otro múltiplo de 2ᴺ3ʳ hasta superar m₀.

En la fase c=5 hay también ejemplos enteros de los siete patrones excepcionales. Escribiendo m=8ᵇu−5 y los grupos A={2}, B={4,5}, E={8,9}, los pares (b,u)=(20,86),(40,145),(40,95),(40,45),(20,18),(20,478),(12,987) pierden respectivamente A, B, E, A+B, A+E, B+E y A+B+E. En esos ejemplos ninguno de los otros siete vecinos entra antes de D. Se verificaron las doce órbitas positivas completas en cada caso.

El programa comprueba las identidades de traslado y las dos clases cortas por iteración directa. Para las semillas pequeñas sigue las órbitas de **todos** sus menores hasta que alcanzan el ciclo 1,2, registra cada sitio y busca el primer cruce. La parte nueva de esta síntesis tiene prueba escrita y cotejos enteros; Lean certifica la fusión en las dos clases cortas. La cota de densidad de la frontera larga tiene prueba escrita con aritmética entera y racional. [Programa reproducible](censar_cobertura_visitas.py)
