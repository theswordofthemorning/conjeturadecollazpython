# Vicuñas. La primera visita cuando una división separa dos subidas

El 159 sube por 239, 359, 539, 809 y 1214. Se divide hasta 607 y vuelve a subir hasta 911. Ningún entero positivo menor que 159 llega a los sitios anteriores. El 111 sí llega a 911 en 16 pasos. La cima de la subida que empieza en 319 = 2·159+1 es 3644 = 4·911. Pasar por esa cima explica por dónde entra el 111.

Tomamos T(x)=x/2 para x par y (3x+1)/2 para x impar. Un candidato m recibe visita en el sitio x si algún entero 1≤a<m llega allí en cualquier número de pasos. Una visita a un sitio anterior se propaga a todos los posteriores. Fijemos t≥2 y tomemos los múltiplos impares de tres cuyos primeros pasos salen de t impares, un par y otro impar, en ese orden. Cada porcentaje usa **toda esta clase** como denominador. Es una densidad natural al enviar el límite de semillas a infinito con t fijo.

| Qué ocurre | Densidad relativa |
|---|---:|
| Un menor llega por primera vez al volver a subir, paso t+2 | 7,7265 % a 9,7697 % |
| Ningún menor visita ninguno de los sitios hasta ese paso inclusive | 87,3048 % a 89,3479 % |

En la [otra salida](DESPUES_DE_LA_RAMPA.md), con una segunda división y t≥4, todos reciben visita antes del descenso. Aquí todos los sitios desde la primera salida hasta la segunda subida están por encima de m. [Cuánto añaden los impares posteriores](SEGUNDA_SUBIDA.md).

## Dos conjuntos de visitantes para la misma semilla

Escriba m=2ᵗu−1 con u impar y 3ᵗu≡3 mod 4. Llame N=(3ᵗu−1)/2 al sitio después de dividir y x=(3N+1)/2 al siguiente. N≡1 mod 3 y N>m. Todo visitante suyo viene de la primera cima. En x las entradas posibles son N y 2x. Como 2x≡1 mod 3, para venir por allí hay que pasar por 4x. Estos dos puntos superan a m. Además, 4x=3^(t+1)u−1 es la cima de los t+1 pasos impares de M=2m+1. Sea A el suceso de visita en la primera rampa de m, y B el de que algún a<m llegue a la cima de M. La primera visita en x es exactamente B menos A. El umbral del alumno se mantiene en m en los dos sucesos.

Puede calcularse la intersección proyectando ambos conjuntos sobre los mismos restos ternarios. Use la notación de [desviaciones de una rampa](RAMPAS_SIN_TOPE.md). Un impar positivo z>1 que alcanza 1 por primera vez con la regla impar 3z−1, quitando todos los doses, codifica h tramos de longitud total S. Ponga F=S−h. Al retroceder h tramos desde el primer sitio visitado de la rampa, la primera desviación de la raíz −1 deja como punto intermedio 2ᶠ(m+1)−z. La desviación inicial es obligada porque entrar por el impar anterior ya sería una visita anterior. Recíprocamente, llegar a cualquier punto intermedio legal hace posible la visita. Resultan los siguientes índices.

| Suceso | Objetivo intermedio del visitante | Índices |
|---|---|---|
| A | 2ᶠ(m+1)−z | 1≤h≤t |
| B | 2^(F+1)(m+1)−z | 0≤h≤t+1 |

Para B se retroceden t+1 tramos en la cima de M. Hay más de t+1 impares disponibles porque el máximo crecimiento con ese presupuesto desde a<m es insuficiente para llegar a la cima de M. Las vueltas iniciales en −1 tienen longitud uno y conservan F. Después de quitarlas quedan los h tramos hasta la primera llegada a 1 desde z en la dinámica 3z−1. Si se quitan todas, queda (z,h,F)=(1,0,0). Cualquier índice admisible se reconstruye anteponiendo esas vueltas. La misma condición binaria que fija la rampa garantiza la integridad en el recorrido real.

## Cuenta y errores

Para un objetivo K(m+1)−z con K=2ᶠ>1 y una palabra de llegada de largo j con s impares, la comparación a<m para semillas suficientemente grandes se decide por 3ˢ/2ʲ>K. La igualdad es imposible. La legalidad pide un resto de destino y módulo 3ˢ. Con 3|m, la clase de m/3 es ((y−K+z)/3)·K⁻¹ mod 3^(s−1), siempre que y≡K−z mod 3. En cada progresión binaria fija, el teorema chino da la misma ley uniforme sobre estos restos. El [control de imágenes tardías](VISITAS_SIN_TOPE.md) permite pasar al reloj ilimitado para los sitios fijos de la órbita. Para B se aplica al sitio x con las dos últimas entradas pares prescritas, o a la cima de M restringiendo sus visitantes a a<m. Eliminar los dos últimos pasos deja a lo sumo el error de la misma cota de imagen. Así se puede agotar primero por palabras finitas y después quitar el reloj.

Se retienen z con h≤2 en A y h≤3 en B, f≤8 en ambos. Estos índices valen para **todos** los t≥2. Para cada objetivo se marca el primer cruce del umbral hasta 18 impares. Sobre 3¹⁷=129140163 clases de m/3, quedan marcadas 2813711 en A, 11084278 en B y 141772 en ambos. Por tanto la parte finita que gana B es (11084278−141772)/129140163. Dos sumandos controlan el resto.

1. Para esos mismos objetivos, cada prefijo que cruza por primera vez con s>18 aporta como máximo 3/3ˢ bajo el dígito ternario prescrito. Hasta j=320 se cuentan con multiplicidad. En j=320, la cola pendiente queda acotada por 3/K² veces el peso total aún vivo, dando a cada palabra el peso 3ˢ/4ʲ. Los dos hijos reparten exactamente ese peso. En el primer cruce el peso es mayor que K²/3ˢ.
2. Para los índices restantes se usa cᵣ/K² según r=(K−z) mod 3, con (c₀,c₁,c₂)=(0,3/5,12/5). Procede de sumar el cuadrado de la ganancia del primer tramo legal. Se sumaron los z≤400000 y h≤50. Fuera del rectángulo basta 4⁻ᶠ≤4⁻ᵇ(9/16)ʰ/z² para b=0 en A y b=1 en B, y la cola de la suma de inversos cuadrados. Para A también se dispone del mayorante global 29721/10⁶ de la ficha de rampas.

Las masas adicionales son ≤7468 y ≤12963 por millón, respectivamente, redondeadas hacia arriba. Al restar A de B, el error de A entra en el extremo inferior y el de B en el superior. Para el complemento de la unión, ambos entran en el extremo inferior. Las cifras de la tabla se calcularon con las fracciones anteriores al redondeo. Se repitió el cálculo con un corte menor y se contrastaron por enumeración directa de palabras las clases hasta nueve impares. El recorrido ordinario hasta 50000 cotejó la identidad de entrada y el coste del visitante. [Censo racional](visitas_una_division.py) · [Contraste independiente](cotejar_una_division.py) · [Salidas reproducibles](evidencia_una_division.txt).

Weaver trata el primer encuentro con cualquier menor y las rampas de ascenso. Lean Assurance Lab estudia el umbral más estricto 2a+1<m. Aquí la entrada por la cima de 2m+1 y el solapamiento se calculan bajo el umbral a<m para cada candidato. [Weaver, teoremas 1 y 4](https://rstation.ai/problems/collatz/papers/178/v1) · [Lean Assurance Lab, §1](https://rstation.ai/problems/collatz/papers/229/v1).
