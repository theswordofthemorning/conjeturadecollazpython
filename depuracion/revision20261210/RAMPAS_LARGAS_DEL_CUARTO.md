# Vicuñas. El cuarto da la primera visita absoluta tras rampas de 18, 19 y 150 impares

Sea T(n)=n/2 para n par y (3n+1)/2 para n impar. Partimos de m=2ᵗu−1, con u entero positivo. Fijamos s=t+1, D=⌈s log₂3⌉ y u≡3⁻ˢ módulo 2^(D−t). En cada fila imponemos además el residuo ternario indicado. La fracción es una cota inferior para la densidad natural relativa **dentro de ambas congruencias en u**.

| Impares iniciales t | Primer sitio visitado J | Primer descenso D | Congruencia adicional | Fracción garantizada |
|---:|---:|---:|---|---:|
| 18 | 30 | 31 | u≡1 mod 3 | 15785097/20971520 |
| 19 | 31 | 32 | u≡2 mod 3 | 7886903/10485760 |
| 150 | 230 | 240 | u≡1 mod 3 | 14722443/20971520 |
| 150 | 230 | 240 | u≡8 mod 9 | 110831559/190840832 |

Para esos candidatos, ningún entero positivo menor que m alcanza un sitio de m anterior a J. El cuarto vecino m−4 alcanza Tᴶ(m) en su propio paso J. En la última fila es, además, **el único entero menor que m que alcanza ese sitio**, a cualquier reloj. En las cuatro filas ninguno de m−1, m−2 y m−3 visita ningún sitio anterior a D. Todos los ejemplos pertenecen al sector 3, es decir, 3^(t−2)u≡3 mod 8. La longitud 150 supera las de las [cinco progresiones anteriores](PRIMER_VISITANTE_ABSOLUTO.md). En la [familia de Weaver](CUARTO_PROTEGIDO_HASTA_EL_DESCENSO.md) crece la fecha J con t fijo. Sigue abierta la existencia de tales primeros visitantes absolutos para longitudes t sin cota.

## Dos referencias para la misma progresión

En la referencia binaria u₀=3⁻ˢ, el candidato racional m₀=2ᵗu₀−1 tiene t salidas impares, una par, una impar y llega a cero. Se sigue el atajo por la paridad del numerador con denominador impar. Hasta D, los enteros de la clase binaria siguen las mismas paridades que esta referencia, al igual que cada vecino sigue las de m₀−d. Los pesos y sitios calculados en el modelo muestran que el cuarto coincide por primera vez en ambos con el candidato en J y que el trío sigue separado hasta D excluido. A igual peso, los sitios son funciones afines con la misma pendiente, de modo que esta prueba se traslada a los enteros. La primera pendiente menor que uno ocurre en D. El descenso físico se sigue para todos los parámetros suficientemente grandes. Las visitas de un vecino fijo con otro reloj o distinto peso tienen densidad cero en cada progresión por el [lema para los cuatro vecinos](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso).

Para todos los demás menores basta comprobar un solo sitio, pues cualquier encuentro previo se propaga hacia delante. Sea j=J−1 en las tres primeras filas y j=J en la última. Ponga a=j−t, P=3ˢ/2ʲ. El blanco físico es y=(3ˢu−1)/2ᵃ. En la referencia **ternaria** u=0 el blanco es z₀=−2⁻ᵃ, el candidato es −1 y el cuarto es −5. Las palabras inversas de h pasos y r≤s salidas impares son legales en y si y sólo si lo son en z₀, porque esto se decide módulo 3ʳ. Sus ganancias directas son G=3ʳ/2ʰ. Para una palabra fija de ganancia G>P el origen es finalmente menor que m. Si G<P resulta finalmente mayor. Si G=P, la factorización fuerza (h,r)=(j,s) y la diferencia entre el origen y m coincide con la diferencia entre su referencia y −1. En esta comparación basta empezar con relojes acotados. La [cota de imagen de un intervalo](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) elimina todos los relojes largos a la vez al tomar densidad, puesto que j y la progresión son fijos e y es inyectiva en u.

## Descartar un cruce en los primeros s impares

Lea hacia atrás, multiplicando la ganancia por 1/2 al duplicar y por 3/2 al usar (2z−1)/3. Si Gᵢ es la ganancia tras i pasos, la referencia inversa satisface

    Gₕ zₕ = −2⁻ᵃ − (1/3) Σ Gᵢ,

con la suma sobre los i cuyo paso inverso acaba de tomar el padre impar. Todas las referencias son negativas. En un primer cruce estricto de P con r≤s se tiene h≤j y cada Gᵢ≤Gₕ. Esto da |zₕ|≤2⁻ᵃ/P+r/3<1+s/3. El mismo argumento sirve para un empate mientras no haya habido cruce.

Hasta h=a el árbol inverso se coteja por bits y, de manera independiente, por tramos de e≥1 pasos que terminan en un padre impar. Si ni siquiera todas las salidas impares restantes alcanzan P antes de a, se corta la rama. Para h≥a todos los nodos legales son enteros negativos −v. Se recorren los v≤⌊1+s/3⌋ y todos los h,r con a≤h≤j, r≤s, G≥P. La palabra debe tener aditivo B=3ʳv−2^(h−a). Se restan los monomios 3^(r−1−i)·2^pᵢ en orden creciente de pᵢ. La valuación binaria del resto fuerza la siguiente posición, de modo que para cada terna hay a lo sumo una palabra.

El cotejo independiente parte de −v, aplica el atajo entero h−a veces y obtiene un entero z y un peso consumido. Para los r′ impares restantes, las últimas a paridades deben ser las del entero z+3⁻ʳ′ módulo 2ᵃ. En efecto, la ecuación directa final exige 3ʳ′z+B′=−1. Se comprueban tanto esta igualdad como el peso efectivo de los bits. Ninguna fila admite cruce estricto de P hasta el grado s. Los únicos empates corresponden a v=1 en las tres primeras y a v=1,5 en la última. En j=230 el cotejo examina 160300 nodos binarios cortos y 368271 ternas enteras.

## Cubrir todos los grados restantes

Un primer prefijo detenido exactamente al tomar el padre impar número s tiene longitud h=j+ℓ con ℓ≥0 y ganancia G=P/2^ℓ. La identidad anterior y la ausencia de cruce dan |zₕ|≤(2ᵗ/3ˢ+s/3)2^ℓ. Aquí h>a y el origen −v es un entero impar. Cada v da a lo sumo una palabra por ℓ. En la raíz física este prefijo termina en −v+2^(h−a)u. Al fijar u módulo 3ᵇ quedan b trits conocidos y, en densidad, todos los posteriores son uniformes. Para otra ganancia estricta se necesitan más impares.

Escriba Q₀(x)=1. Para b≥1, Qᵦ(x) es la suma de las ganancias cuadradas tras los siguientes b padres impares legales desde x módulo 3ᵇ. Para el primero se suma sobre e≥1 con 2ᵉx≡1 mod 3, con peso 9/4ᵉ y nuevo residuo (2ᵉx−1)/3 módulo 3^(b−1). El sumando sin el peso se repite con periodo 2·3^(b−1), así que se suma la serie geométrica exactamente. El verificador coteja cada tabla mediante la identidad de un solo paso, 4Qᵦ(x)=Qᵦ(2x)+9·𝟙_{x≡2 mod 3}Qᵦ₋₁((2x−1)/3).

Se descarta cualquier resto con cruce estricto antes de consumir esos b impares. En las progresiones de la tabla ese descarte nunca se activa. En la frontera de b impares, la [cota cuadrática del primer cruce](../revision20261209/ANTEPASADOS_POR_FACTOR.md) da, por unión, una masa ≤4^(−ℓ)Qᵦ(x) para todos los cruces desde esa frontera, incluidos los que ocurren allí. Vale también cuando la ganancia ya supera P en la frontera porque entonces el sumando supera uno. Para ℓ<12 se suman exactamente todos los prefijos por las dos pruebas de palabra. Para ℓ≥12 ningún cruce puede preceder a la frontera, ya que (3/2)^(b−1)≤2¹². El número de prefijos a longitud j+ℓ es ≤(1+s/3)2^ℓ. Así toda la cola suma a lo sumo 2^(1−12)(1+s/3)·max Qᵦ.

En la última fila b=2 y max Q₂=492/91. La masa enumerada es 54147129/190840832 y la cola es ≤451/3328. Su complemento da la cota de la tabla. Allí sólo el empate −5 corresponde a un entero menor. La primera cita equilibrada de m−4 es J y sus visitas desequilibradas previas son nulas en densidad. Esto prueba la primera fecha y la unicidad simultáneamente.

[Cotejo entero y racional](cotejar_rampas_cuarto_absoluto.py) y [salidas reproducibles](evidencia_rampas_cuarto_absoluto.txt). [Lean](VicunasRampaLarga.lean) certifica en su núcleo, sin axiomas, el prefijo de paridades, los pesos y sitios del cuarto y del trío y el primer descenso para un representante físico de cada longitud. El descarte inverso finito usa los dos algoritmos de enteros. Las cotas infinitas y la transferencia a densidad tienen prueba escrita.

La [cuenta en el descenso](SALTO_DE_UNO_A_ONCE.md) extiende la última fila hasta el sitio 239 y determina cuántos menores entran en el 240.
