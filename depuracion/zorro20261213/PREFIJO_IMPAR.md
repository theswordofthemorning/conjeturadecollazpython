# Ratón, Leonas y Cigarras · La intersección de dos fallos a tiempo limitado

16 de diciembre de 2026 · [Fallo menor](FALLO_MENOR.md) · [Barrera de un cuarto](CONTINUACION_REAL.md) · [Control](evidencia_prefijo_impar.txt)

**Con h pasos, el número de orígenes que siguen sin resolver por reunión directa y por el doble descenso tiene exponente H₂(log₃ 2)=0,9499555…** La cota inferior ya vale exigiendo que x nunca baje de sí mismo en ese plazo. Se pueden probar simultáneamente todos los saltos hasta ⌊(log₂ h)/4⌋ y el exponente se conserva.

En los positivos usar T(n)=n/2 para pares y (3n+1)/2 para impares, incluso después de 1. Tomar 2ʰ≤k<2^(h+1), x=9k+2, R(x)=9x+2 y wₜ para el peso de las primeras t entradas. Fijar 1≤D≤⌊(log₂ h)/4⌋, entero, para h grande. Contar x una sola vez en P(h,H,D) cuando se cumplan ambas condiciones.

1. Ningún Rᵈ(x), 1≤d≤D, se reúne con x en dos relojes de 0 a H.
2. Al menos uno de x,R(x) no alcanza en ese plazo ningún z con 12(z+1)≤x.

Para D=1 son exactamente los pendientes del [paso de inducción](FALLO_MENOR.md) con plazo H. Para D>1 se descartan además todos los saltos más largos que tienen éxito. Un encuentro a distancia mayor que uno por sí solo no demuestra Bien(k).

Sea a=ln 2/ln 3 y H₂(p)=−p log₂ p−(1−p)log₂(1−p). Se obtiene, uniformemente en D,

    P(h,h,D) = 2^((H₂(a)+o(1))h),
    P(h,h+⌊h/20⌋,D) ≥ 2^(0,918h) para h suficientemente grande.

## 1. Por qué no puede haber más

Para z=x o R(x) se cumple Tʰ(z)≤19·3^(wₕ(z)+2), por la [cota afín](CONTINUACION_REAL.md#2-la-continuación-real-del-origen). Si la segunda condición se cumple, en uno de esos sitios wₕ(z)≥ah−O(1). Cada sitio recorre todas las palabras de h entradas una vez porque la pendiente respecto a k es impar. Basta sumar dos colas binomiales. Para p>1/2 la cuenta de palabras con peso ≥ph es ≤2^(hH₂(p)), sumando las probabilidades de esas palabras bajo la ley de parámetro p. Tomar p=a−O(1/h). Esto da la cota superior sin suponer independencia entre sitios.

## 2. Un solo prefijo para colocar a todos los visitantes por debajo en peso

Poner s=⌈h^(9/10)⌉. Forzar las primeras s entradas de x impares equivale a x≡−1 módulo 2ˢ. En esos pasos, las paridades de Rᵈ(x) son las del entero negativo Rᵈ(−1)=−(3·9ᵈ+1)/4. Basta la congruencia inicial y que T conserva un bit menos de congruencia en cada paso. Los enteros negativos sólo se usan para leer ese prefijo.

Escribir n para la magnitud inicial de ese negativo. Un paso impar transforma la magnitud m en (3m−1)/2≥m y un par la divide por dos. Por tanto no se puede llegar a magnitud uno con menos de 3d pares, ya que n>2^(3d−1). Mientras m>1 una racha de r impares exige 2ʳ dividiendo a m−1, por la identidad 2ʳ(m_final−1)=3ʳ(m−1). En la fecha t tenemos m≤2ᵗn≤2^(t+4d). La próxima entrada par se habrá consumido a más tardar en 2t+4d+1. Iterando, los 3d pares se consumen antes o en

    (4d+1)(2^(3d)−1) = O((1+log h) h^(3/4)) < s.

En d=1 usar los siete pares de −7 en las primeras veinte entradas. Sea Jₜ=wₜ(x)−2d−wₜ(Rᵈ(x)). Así para todo h suficientemente grande,

    Jₛ≥5 en d=1,    Jₛ≥d en 2≤d≤D.

El signo es el opuesto al usado con pocos impares en la [ley común](LEY_COMUN.md). Ahora importa que el origen siga por encima de su altura inicial.

## 3. Conservar el signo y la altura

Fijar a<p≤2/3. En los h−s bits restantes de x elegir impares con probabilidad p, independientemente entre entradas. El mismo bit decide todos los saltos. Mientras J>0 escribir Tᵗ(x)=3^J Tᵗ(Rᵈ(x))+b con b entero. La discordancia se conoce antes de leer el nuevo bit por la paridad de b. En ella J sube cuando x entra impar y baja cuando entra par. Fuera de ella no cambia.

Con ρ=(1−p)/p, el proceso ρ^J detenido en cero tiene media condicional constante. Luego el riesgo de contacto con cero en cualquiera de las distancias es a lo sumo

    ρ⁵ + Σ_{d≥2}ρᵈ ≤ (3/5)⁵ + 9/10 < 1.

Aquí a>5/8 porque 3⁵<2⁸. Queda una masa positiva uniforme sin contactos durante los h−s pasos.

Simultáneamente, salvo o(1) de masa, todos los pesos desde s difieren de s+p(t−s) en a lo sumo h^(4/5). Basta detener la suma centrada en el primer exceso y acotar su segundo momento por h. Para s≤t≤h esto da wₜ(x)>at, pues (1−p)s domina el error. En los primeros s pasos la desigualdad vale para t>0 por construcción. Luego Tᵗ(x)≥3^wₜ⁽ˣ⁾ x/2ᵗ>x para 1≤t≤h.

En las palabras retenidas la probabilidad individual condicionada al prefijo es 2^(−H₂(p)h+o(h)), ya que s=o(h) y el peso restante es p(h−s)+o(h). Se obtienen al menos 2^((H₂(p)−o(1))h) enteros distintos. Para cada d descartar las palabras de visitante con peso en h menor que h/4 cuesta ≤2^(5h/6) por el recuento uniforme. Incluso sumando sobre d≤D la pérdida es despreciable por H₂(p)≥H₂(2/3)>0,918.

En ambas órbitas las entradas hasta h valen al menos 2^(h/4) por el peso final. Hasta h+⌊h/20⌋ siguen siendo exponencialmente grandes. Por la [separación de dos relojes](CONTINUACION_REAL.md#3-reunión-física-y-recuento), un encuentro sólo podría ocurrir a tiempos iguales con J=0. Tal igualdad se mantendría hasta h, contradiciendo Jₕ>0. Esto vale incluso para contactos propuestos antes de s. Haciendo p bajar hacia a después de tomar el límite inferior en h se obtiene el exponente exacto anunciado.

## 4. Un 5 % adicional

Usar p=2/3. El peso en h es (2/3+o(1))h. Incluso si todas las entradas siguientes fueran pares, 3^wₕ⁽ˣ⁾>2^(1,05h) para h grande por 3^40>2^63. El origen sigue sobre x en todo el plazo.

Para mantener J positivo aplicar la [prueba de la ley común](LEY_COMUN.md#2-cobrar-la-espera-antes-de-conocer-el-signo) a los h−s pasos libres. En detalle, al intercambiar los sitios, b tiene las mismas actualizaciones que el aditivo de esa prueba. En discordancia la probabilidad de subida es 2/3. En concordancia ahora se elige la rama impar con 2/3. La espera de salida desde valoración alta sigue dominada por una geométrica de media tres porque cada rama tiene probabilidad al menos 1/3. Los ahorros al conocer el signo usan las mismas probabilidades de subida y bajada. El potencial y el cuarto momento son uniformes en el aditivo inicial y en el nivel inicial entre 1 y M−1, con M=⌊159(h−s)/2000⌋. Aquí Jₛ≤s<M para h grande. Los riesgos de agotar el tiempo y de volver desde M suman o(1) sobre los D saltos. El riesgo de tocar cero ya se descontó en el apartado 3.

Queda masa positiva con Jₕ>⌊79(h−s)/1000⌋>⌊h/20⌋ para todos esos d. En un paso se pierde como máximo una unidad. Las dos trayectorias conservan la separación hasta el nuevo plazo. El recuento con H₂(2/3)>0,918 da la segunda desigualdad.

## 5. Qué falta en la copa

Los orígenes con pocos impares motivaron una regla de descenso que absorbe una familia entera de la barrera anterior. En los nuevos ejemplos, con muchos impares, ni siquiera desciende el primer sitio. En particular la reunión directa y el doble descenso no cubren todos los índices a esos plazos. El exponente de posibles primeros fallos no mide la población de fallos permanentes. La [cuenta del menor visitante](ENTRADA_EXTERNA.md) limita las búsquedas con reloj propio corto. La [consulta anterior](CONSULTA_ANTERIOR.md) trata una progresión incluso cuando ninguna de las primeras imágenes de x es pequeña.

En h=20, de 1 048 576 orígenes, el par directo se reúne en 130 276, ambos sitios bajan al corte en 226 172 y los dos filtros coinciden en 77 238. Se ganan 148 934 frente a la búsqueda directa y quedan 769 366. Al permitir 21 pasos y cuatro distancias, 21 793 siguen sin ninguna reunión y sin que x baje de sí mismo. El primero es 9 437 231. Este último recuento impone una condición más fuerte que el fallo del doble descenso.

[PrefijoImpar.lean](PrefijoImpar.lean) comprueba la magnitud antes del número requerido de pares, el ejemplo de −7, los márgenes de probabilidad y de peso y las comparaciones de potencias. El crecimiento del prefijo, la probabilidad y el exponente tienen prueba escrita. La separación usa la misma cota externa que en la continuación real. El [control independiente](control_fallo_menor.py) comprueba también un prefijo positivo común a los primeros 64 visitantes en ambas progresiones. Con las dependencias de [LeyComun](CONTINUACION_REAL.md#5-comprobación-y-alcance) en LEAN_PATH ejecutar

    lean --version
    lean PrefijoImpar.lean
    python3 -B control_fallo_menor.py --alturas 1 2 3 8 12 15 16 17 20 --saltos 4 --prefijo 64
