# Vicuñas. Una subprogresión con visitante menor dentro de cada progresión aritmética

Para cualesquiera d≥1 y 0≤r<d, la progresión positiva x≡r mod d contiene una subprogresión infinita **en la que cada x recibe una visita de un positivo a<x, a≡3 mod 24**. Se pueden fijar los dos relojes y la palabra del visitante para toda esa subprogresión. En clases de unidades módulo tres el encuentro ocurre ya en x. En general basta el sitio j≤v₂(d)+1. El mapa es T(n)=n/2 en pares y (3n+1)/2 en impares, con relojes a partir de cero.

Por ejemplo, todos los x=31+108t, t≥0, reciben en su propio origen al menor a=27+96t. Los tres pasos de T son 41+144t, 62+216t y 31+108t. Todo x así cubierto comparte el futuro de a. La [construcción para dos familias prescritas](CRUCES_ENTRE_PROGRESIONES.md) permite cambiar también la progresión del visitante. Para la reducción por [menor contraejemplo](COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) sigue faltando cubrir **cada miembro** de los restos pendientes.

## Presupuesto para gastar las primeras M cifras

Desde toda unidad positiva y módulo tres y para todo M≥1, existe una palabra inversa con exactamente M inversiones impares y a lo sumo ⌊7M/6+4⌋ duplicaciones. Su último sitio sigue siendo unidad. E duplica y O envía y a (2y−1)/3 cuando es entero. Cada O legal aplicada a un positivo da un impar positivo.

Para probar la cota asistida por cálculo, fijemos p=11. En cada unidad u módulo 3ᵖ sea V₀(u)=0. Para pasar a Vₙ₊₁ se toma el máximo sobre los tres levantamientos w de u módulo 3^(p+1) del mínimo de

    d + Vₙ((2^(d+1)w−1)/3 mod 3^p),

sobre d≥0 que den división exacta con cociente unidad. Cada y real proporciona uno de estos w y permite elegir el d ganador. Una inducción sobre n garantiza el presupuesto Vₙ(y mod 3ᵖ) para ese y. El máximo permite incluso que las nuevas cifras sean desfavorables a cada paso.

Dos genera las unidades módulo cada potencia de tres, como se prueba en la [construcción convergente](VENTANAS_SIN_MENORES.md). Sobre ese ciclo, el mínimo C(w) satisface C(w)=min(D(w),1+C(2w)), con D(w) el valor de hacer O inmediatamente o infinito. Hay al menos una salida finita. Basta una vuelta para alcanzar cualquiera de ellas. Dos pasadas en orden inverso calculan todos los mínimos, incluida la frontera circular. Se comprueban además las ecuaciones locales en los niveles de cierre.

La tabla entera de 118098 unidades da V₈₃(u)=V₇₁(u)+14 en **todas** las coordenadas. Sobre 0≤n≤83 el máximo de 12Vₙ(u)−14n es 48. El operador de recurrencia conmuta con sumar una constante, así que la traslación por 14 se repite cada doce niveles futuros. Esto prueba 6V_M(u)≤7M+24. El cálculo cubre todos los estados del certificado y el paso a cualquier M es una inducción. El [programa](cotejar_presupuesto_inverso_uniforme.py) también reconstruye caminos físicos desde enteros concretos.

## Construcción de toda una subclase

Sea y una clase unidad módulo 3ᴹ. Desde un representante se elige la palabra anterior. Las M inversiones impares son legales para todo representante y, tras ellas, al avanzar 3ᴹ en y el nuevo origen aumenta en 2^(M+e), donde e cuenta las duplicaciones. Las últimas cifras ternarias del origen quedan libres. Añadimos en sentido inverso O^(M+7)EOO. Cada O fija la siguiente cifra ternaria del parámetro y deja un incremento coprimo con tres. Una cifra final impone 3∣a. Como la palabra empieza por OOE en sentido directo, a≡3 mod 8 y por tanto a≡3 mod 24.

Queda una clase de y módulo 3^(2M+10) dentro de la inicial. La pendiente del visitante en función de y cumple

    g = 2^(2M+10+e)/3^(2M+9)
      ≤ (2^14/3^9) · (2^19/3^12)^(M/6) < 1.

Cada O resta una constante positiva de la expresión inversa y E sólo escala. Así 0<a<gy<y para **cada** y positivo en la clase. La longitud es a lo sumo ⌊19M/6⌋+14. Se preserva cualquier congruencia binaria o de módulo coprimo con tres por el teorema chino. La proporción garantizada dentro de la clase ternaria inicial es al menos 3^(−M−10). Si añadimos dos O antes de EOO, g se multiplica por 4/9 y queda por debajo de 1/2. Se gastan dos cifras y dos pasos más.

## Una prueba corta e independiente de la existencia

La existencia de una subclase en cada familia también admite una prueba sin recurrencia calculada. Módulo nueve, O es legal y da otra unidad cuando el sitio anterior vale 2 u 8. En el ciclo de duplicaciones 1,2,4,8,7,5 siempre se llega a uno de esos dos restos en a lo sumo tres duplicaciones. Gastar M cifras cuesta así a lo sumo 3M duplicaciones. Alargar la cola de O hasta tener en total 6M+2 impares y añadir una sola E antes de las dos últimas O da pendiente a lo sumo (8/9)(512/729)ᴹ<1. Son a lo sumo 9M+3 pasos. Dos O adicionales dan de nuevo pendiente menor que 1/2. El mismo levantamiento impone la clase A. La tabla de once cifras reduce el reloj garantizado a ⌊19M/6⌋+14.

## Clases aritméticas arbitrarias

Si 3∤d se fija primero cualquier subclase de unidades módulo tres compatible con x≡r mod d. Si la clase ya consta de unidades, se procede con sus M=v₃(d) cifras fijadas, o con M=1 al haber impuesto una. En ambos casos vale j=0.

Queda la clase formada por múltiplos de tres. Fíjese v=v₂(x) en una subprogresión, con v≤v₂(d). Si la clase ya fija una valoración menor se usa esa. En caso contrario basta escoger el bit siguiente. El sitio obtenido en v divisiones y una salida impar es

    y = (3x/2ᵛ+1)/2,       y≡2 mod 3,       y≤2x.

Al recorrer la subprogresión, el incremento en y tiene valoración ternaria M=v₃(d)+1. El resto de ese incremento es invertible módulo toda potencia de tres. Se aplica al sitio y la construcción con las dos O adicionales y se levanta la clase resultante a x resolviendo una congruencia lineal. Cada uno de sus x recibe en el sitio j=v+1 al visitante a<y/2≤x, en h≤⌊19M/6⌋+16. La elección del bit y la intersección con las cifras ternarias sólo refinan el módulo una cantidad finita.

La [salida reproducible](evidencia_presupuesto_inverso_uniforme.txt) incluye seis caminos hasta M=256 y un contraste directo en **las 8256 clases** de todos los módulos d≤128, incluidas las de resto cero. Se comprobaron la pendiente, el período, las paridades y los encuentros sobre tres representantes en cada clase. [Lean](VicunasTritLibre.lean) formaliza la familia 31+108t, la desigualdad de potencias y la iteración de una traslación. La recurrencia finita y el levantamiento modular tienen prueba escrita y verificación entera.
