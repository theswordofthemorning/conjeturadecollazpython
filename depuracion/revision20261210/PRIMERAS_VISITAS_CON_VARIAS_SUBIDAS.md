# Vicuñas. Primeras visitas absolutas del cuarto al intercalar otras subidas

Sea m=2ᵗu−1. Después de las t salidas impares iniciales, las siguientes salidas impares ocurren en las posiciones de la segunda columna, contadas desde cero a partir del sitio t. Todas las demás salidas hasta el primer descenso D son pares. La primera visita de cualquier entero positivo menor que m ocurre exactamente en J y m−4 llega allí en su propio paso J. Los tres vecinos intermedios quedan fuera hasta D excluido. En cada fila se dan garantías adicionales sobre el sitio de la cita o los siguientes.

| t | Posiciones impares siguientes | J | D | u mod 9 | Visitantes en la cita y después | Por millón, al menos |
|---:|---|---:|---:|---:|---|---:|
| 172 | 1,101 | 274 | 276 | 5 | Otro menor llega al mismo sitio J | 823347 |
| 176 | 1,10 | 273 | 283 | 2 | Sólo m−4 en todo el tramo anterior al descenso | 660858 |
| 203 | 1,119 | 323 | 325 | 7 | Otro menor llega al mismo sitio J | 816578 |
| 204 | 1,119 | 324 | 327 | 8 | Otro menor llega al mismo sitio J | 816532 |
| 401 | 1,5,237 | 639 | 641 | 7 | Sólo m−4 en todo el tramo anterior al descenso | 689821 |
| 473 | 1,57,276 | 750 | 755 | 7 | Sólo m−4 en la cita J | 685794 |
| 540 | 1,89,317 | 858 | 861 | 8 | Otro menor llega al mismo sitio J | 834477 |

El denominador de cada fracción es una progresión binaria y ternaria explícita. Para posiciones p₀,…,pₖ₋₁, escriba s=t+k, C=Σᵢ3^(k−1−i)2^pᵢ−3ᵏ. Se fija u≡−C/3ˢ módulo 2^(D−t) además del resto módulo 9 de la tabla. Se toma densidad natural en los u positivos de esa progresión, admitiendo cualquier reloj del visitante. Todos los casos pertenecen al sector 3. Estos certificados amplían la [rampa con un único impar adicional](RAMPAS_LARGAS_DEL_CUARTO.md). La pregunta sobre longitudes iniciales no acotadas sigue abierta.

## Elegir las salidas de dos trayectorias que se reúnen

En la referencia firmada u=0, el candidato llega a −1 tras los t pasos iniciales. El cuarto reproduce el ciclo de −5, con sitio cₜ=−5,−7,−10 según t módulo tres y peso wₜ=2⌊t/3⌋+(t mod 3). Para volver a coincidir en peso, el cuarto requiere n=t+k−wₜ impares en el tramo siguiente. La igualdad de las dos expresiones afines después de ese tramo exige

    B_cuarto = |cₜ|·3ⁿ + C.

Las posiciones de los n impares del cuarto están forzadas por las sucesivas valuaciones binarias del aditivo. Esto permite buscar posiciones del candidato y recuperar el camino del cuarto sin explorar todos los caminos de ambos. La igualdad de expresiones asegura que el mismo parámetro binario realiza las dos palabras: para cada una, la integridad de la imagen final equivale a la congruencia de la palabra. Se completa con mitades y se verifica el primer encuentro en ambas trayectorias. En la referencia binaria u₀=−C/3ˢ la última salida impar del candidato produce cero. El cotejo racional verifica todas las fechas para éste, el cuarto y los tres vecinos. En densidad, el descenso ocurre cuando la pendiente atraviesa uno por primera vez.

## Comprobar la prioridad absoluta

Para j=J−1, J o D−1, según la garantía deseada, se consideran sólo las posiciones p<término, donde término=j−t. Sean k′ su cantidad, s′=t+k′ y C′ el mismo aditivo corregido calculado con esas posiciones. El blanco es (3ˢ′u+C′)/2^(j−t), la referencia ternaria z₀=C′/2^(j−t) y la pendiente P=3ˢ′/2ʲ. El [máximo por grados](MAXIMO_INVERSO_POR_GRADOS.md) a presupuesto s′ es P en cada sitio auditado. Los únicos empates corresponden a la referencia −1 si j<J y a −1 y −5 si j≥J. En los casos con otro visitante obligatorio en J, el algoritmo exhibe una palabra legal de ganancia estrictamente mayor cuando se añade ese sitio. Su reloj y su aditivo constan en la evidencia. Esto separa a dos menores incluso si uno de ellos alcanza el sitio con un reloj muy distinto del candidato.

Para el resto de palabras, un prefijo detenido en el impar inverso número s′ tiene largo h=j+ℓ. Si Aᵢ acota la ganancia a grado i, su origen firmado z está en

    2^(h−j)·C′·2ᵗ/3ˢ′ − 2^ℓ Σᵢ Aᵢ/(3P) ≤ z ≤ 2^(h−j)·C′·2ᵗ/3ˢ′.

Es un entero impar y en la raíz física se convierte en z+2^(h−j+t)u. El intervalo tiene anchura F·2^ℓ con F=ΣAᵢ/(3P). Por tanto contiene a lo sumo 1+F·2^ℓ/2 enteros impares. El verificador enumera los grados con ganancia al menos P/8 para establecer las Aᵢ. En ℓ<B se comprueba cada origen y se suma la masa condicionada Q₂ en su clase módulo 9, tras controlar cualquier cruce antes del segundo padre impar. Para ℓ≥B toda la cola queda por debajo de (492/91)(F/2ᴮ+4/(3·4ᴮ)). Se tomó B=10 en las cuatro primeras filas y B=12 en las otras tres. El [control de imagen](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) permite pasar de los relojes acotados a los visitantes físicos a cualquier tiempo.

[Verificador](cotejar_segundo_impar.py) y [cálculos exactos](evidencia_segundo_impar.txt). [Lean](VicunasSegundoImpar.lean) comprueba sin axiomas los siete recorridos y las cuatro palabras rivales. La transferencia a densidad y las colas tienen prueba escrita.
