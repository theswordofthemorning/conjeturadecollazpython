# Perdices. Oscilación que exigiría una fuga de crecimiento a lo sumo cuadrático

Sea xⱼ=Tʲ(n) la órbita de un entero positivo bajo el atajo, con todos sus valores distintos. Supongamos xⱼ≤A(j+1)² para todo j suficientemente grande. Tome los índices desde N hasta N+⌊N/ln N⌋ y divida el valor mayor por el menor de ese bloque. Entonces

    liminf_(N→∞) (máximo del bloque)/(mínimo del bloque) ≥ R*,
    con 5,7544 < R* < 5,7545.

En particular, en **cada** bloque suficientemente tardío se supera un factor 5,75. La altura puede oscilar en cualquier orden. La hipótesis sólo acota los valores por arriba. Faltaría controlar la frecuencia o el coste de las salidas y reentradas para excluir todas las fugas cuadráticas.

## Permanencia a escala X

Ponga p=log₃2, a=1−p y g=2−log₂3. Para 3<R<6 escriba d=log₃(R/3), H(R)=d−g·max(0,d−a). Un tramo inyectivo que permanece L pasos en [X,RX] satisface, para cada ε>0 y todo X entero suficientemente grande según R y ε,

    L ≤ X^(H(R)+ε).

Esto mejora la cuenta de enteros disponibles en la franja. Para R=5, H es aproximadamente 0,42517. Para R=23/4, H<0,499588. En el extremo R=3 hay una [cota logarítmica exacta en orden](FRANJA_TRES.md).

**1. Contar palabras en la franja.** Tome k el menor entero con 2ᵏ>(R−1)X y considere todas las semillas que permanecen k pasos. Dos semillas distintas producen palabras de k paridades distintas, pues la palabra determina el resto módulo 2ᵏ. Sea Sⱼ el número de salidas impares anteriores al paso j y z=log₃(x₀/X). Para 0≤j≤k se tiene

    log₃(xⱼ/X) = z + Sⱼ − jp + eⱼ,
    0 ≤ eⱼ ≤ k/(3X ln 3).

La igualdad sale del producto de los factores 1+1/(3xᵢ) en las salidas impares y de xᵢ≥X. El lado izquierdo está entre 0 y w=log₃ R.

Fije η>0 pequeño y cubra los posibles z en [0,w] por un número finito de intervalos [u,u+η]. Para X grande, eⱼ≤η. En cada celda, Sⱼ pertenece a los enteros de [jp−u−2η, jp−u+w]. La longitud es 1+D donde D=d+2η<p. En cada fecha hay uno o dos niveles enteros. La posición fraccionaria del extremo izquierdo gira con paso p. Las fechas en que hay dos niveles corresponden a un arco de longitud D. Incluir los extremos cambia un número acotado de fechas, ya que p es irracional.

**2. Contar opciones consecutivas.** En k+1 fechas hay Dk+o(k) fechas dobles, por distribución uniforme de la rotación irracional. Dos fechas consecutivas son dobles con frecuencia max(0,D−a). En efecto, el arco y su traslado a distancia a tienen ese solapamiento porque D<p=1−a. Nunca hay tres consecutivas. Los tres puntos, con huecos a, a y 1−2a en el círculo, requieren un arco de longitud al menos 1−a=p. Aquí 1/3<a<1/2.

Una fecha doble aislada da a lo sumo dos opciones. Un par de fechas dobles consecutivas da a lo sumo tres en lugar de cuatro. Si las parejas de niveles son {v,v+1} y {t,t+1}, las dos transiciones cruzadas v+1→t y v→t+1 no pueden incrementar ambas en cero o uno. Todos los pares de fechas dobles son disjuntos. Por ello el logaritmo en base dos del número de palabras por celda es a lo sumo

    [D − (2−log₂3)·max(0,D−a)] k + o(k).

Una palabra queda determinada por sus Sⱼ. Sumar sobre las celdas cuesta una constante multiplicativa para η fijo. Primero haga crecer X y después reduzca η a cero. Como k=log₂X+O_R(1), para cada ε>0 el número de inicios que sobreviven k pasos es ≤X^(H(R)+ε/2) para todo X suficientemente grande. En una sola visita inyectiva de longitud L hay L−k+1 inicios distintos si L≥k. El término adicional k cabe en la cota anunciada porque H(R)>0.

**3. Volver a una sola órbita.** Defina R* por H(R*)=1/2 en 9/2<R*<6. Equivale a R*=3^(1+d*) con d*=(1/2−ga)/(1−g). La función H es estrictamente creciente. Si un bloque tardío de longitud ⌊N/ln N⌋ tuviera razón máximo/mínimo ≤R para algún 3<R<R*, todos sus pasos quedarían en [X,RX], con X el mínimo de ese bloque. X→∞ por inyectividad y X≤A(N+1)². Elija ε con 2(H(R)+ε)<1. La cota anterior daría N/ln N−1≤constante·N^{2(H(R)+ε)}, imposible para N grande. Esto vale para cada R<R* suficientemente próximo a R* y demuestra el límite inferior, sin afirmar que el cociente alcance R* en cada bloque.

## Contexto y validación

El trabajo clásico de García y Tal cuenta los valores de una órbita divergente que caen en un intervalo, incluyendo visitas separadas. Aquí han de permanecer todos los pasos consecutivos en la franja, lo que permite contar las palabras enteras de paridad. En el mapa, esta pieza conecta la [complejidad de Perdices](../perdices20261007/COMPLEJIDAD.md) con la pregunta por la [media de llegadas](MEDIA_LLEGADAS_COMUNES.md). La prueba no precisa una hipótesis externa sobre fugas ni una forma de la hipótesis de Riemann. No se establece prioridad bibliográfica. [García y Tal, Acta Arithmetica 90 (1999)](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf).

El preprint 292 del Lean Assurance Lab también considera enteros distintos de altura polinómica. Su §6 mide dígitos dentro de la escritura binaria de cada impar. Aquí se cuentan las paridades sucesivas en el tiempo y la razón entre alturas de la misma visita. [Preprint 292, §6](https://rstation.ai/problems/collatz/papers/292).

El [verificador](cotejar_franjas.py) encierra logaritmos entre racionales mediante la serie de 2·atanh, y coteja las transiciones por una cuenta de caminos independiente. [Lean](FranjasUnaOrbita.lean) comprueba la incompatibilidad de las dos transiciones cruzadas. La distribución uniforme, la estimación asintótica y la deducción para la envolvente cuadrática tienen prueba escrita. [Evidencia](evidencia_franjas.txt).

Con [reentradas permitidas](OCUPACION_CON_REENTRADAS.md), cada franja de razón tres deja fuera más de 1/8 de los pasos de esos bloques. Queda acotar por arriba los [retornos a una misma escala](CRUCES_DE_ESCALA.md).
