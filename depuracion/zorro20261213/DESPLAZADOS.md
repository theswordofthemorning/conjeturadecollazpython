# Ratón y Leonas · Visitantes desplazados en el corte 16

15 de diciembre de 2026 · [El caso de una unidad](VECINO_ANTERIOR.md) · [Los ocho niveles](SALIDA_OCHO.md) · [Tandas](TANDAS.md) · [Dos controles](evidencia_desplazados.txt)

**Se pasa del 27,91978 % al 35,82711 % de la población pendiente con una reducción a un menor.** Se añade una regla de encuentro. Primero se localiza un menor que visite algún sitio cercano al centro en el corte 16. Se guarda cuánto los separa. Se exige después que las dos trayectorias se junten con el mismo número de pasos y el mismo peso. En 4882 de los 6800 padres aparecen reducciones adicionales. Las otras 1918 clases no tienen visitante inicial dentro del radio estudiado, con la exigencia de ser menor ya en el representante mínimo.

La unidad es la densidad natural relativa en los 6800 padres módulo 589824, todos con la misma masa. Una clase puede quedar cubierta sólo en parte. Se usa T en positivos, x/2 para el par y (3x+1)/2 para el impar, continuando después de 1. El peso w cuenta las entradas impares desde cero. El resultado es un enlace con un menor. Para llegar a 1 por inducción hace falta cubrir los orígenes pendientes.

## Fórmula y copa sobre el mismo índice

Sea r el representante mínimo del padre. Poner M=589824, x=T¹⁶(r), p=w₁₆(r)+2. Para cada entero d con 0<|d|≤D exigir un visitante

    0<m<r,    Tʲ(m)=x+d,    v=wⱼ(m)≤p,    B=2ʲ·3^(p−v)≤M.

En cada origen n=r+Mt el menor m+Bt visita X+d con X=x+3ᵖt=T¹⁶(n). Esta condición se resuelve por inversas enteras, incluyendo el reloj cero. Se conserva un [testigo por cada pareja de padre y distancia con signo](desplazados_20261215.jsonl). Hay 51 566 para D=128.

A continuación se pide

    Tᴸ(X+d)=Tᴸ(X),    w_L(X+d)=w_L(X).

Basta evaluar una vez por X módulo 2ᴸ. Si los dos sitios se trasladan juntos en 2ᴸ, el peso de cada uno se conserva y los valores finales cambian en 3 elevado a ese peso. La igualdad del peso permite trasladar el encuentro en ambos sentidos mientras los sitios sean positivos. Al prolongar j y 16 en L pasos, el coste de la pendiente y el paso de la progresión se multiplican por 2ᴸ. Se obtiene F para toda la subclase. [Lean 4.32.2](VisitanteDesplazado.lean) comprueba `mismaDiferencia` y `desplazadaClase` con propext y Quot.sound.

Para combinar distancias, cada X debe servir a la vez para todas las preguntas del mismo origen. Se toma la unión de sus respuestas sobre el mismo resto X módulo 2ᴸ. En particular, no se suman los aciertos de cada visitante por separado. La elección del radio y el plazo es exploratoria. Las cuentas para cada elección son exactas.

## Descontar lo ya cubierto

La base previa es la unión del [corte binario 19 y los ocho niveles](SALIDA_OCHO.md#qué-gana-la-copa) con [las seis progresiones](VECINO_ANTERIOR.md#aporte-independiente). Su masa es 101927363031/365072220160. Para los plazos L=16,21 se usa un denominador común por fila de 6800·2^(20+L).

1. El corte binario depende de n módulo 2¹⁹. En cada padre esto equivale a fijar X módulo 8, porque 3ᵖ es impar y M/2¹⁶=9. Primero se descuentan esas clases.
2. Si X≡−1 módulo 2ᴸ, ningún d del radio puede servir. El centro tiene L impares y el otro sitio necesitaría las mismas L entradas impares, que obligarían a 2ᴸ divisor de d.
3. En los demás restos, s=v₂(X+1)<L. Si s=0 los ocho niveles no aportan nada. Si s≥1, W=3ˢ(X+1)/2ˢ queda fijado módulo 2^(L−s). Entre las 2²⁰ posiciones impares de W módulo 2²¹, las compatibles son equiprobables. Se suman las que admiten un nivel k≤min(s,8) disponible en ese padre. Cada una pesa 2^(L−s−1) unidades dentro de las 2²⁰ del resto X.
4. Para las seis progresiones se verifica el resto X≡8185 módulo 65536 y el sufijo de impares con dos pares. En ambos plazos el solape es cero. Una visita desplazada ya daría F en 16+L, así que en esos seis casos no puede aparecer antes del segundo par.

## Resultado en los diez cruces

Todos los porcentajes se refieren a los padres pendientes. «Sola» mide la regla añadida antes de descontar la parte ya explicada. «Ganancia» expresa puntos porcentuales sobre la base previa.

| L | Radio D | Sola | Solape | Ganancia | Unión | Padres que ganan |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 1 | 0,39647 | 0,34039 | 0,05609 | 27,97587 | 70 |
| 16 | 4 | 3,92020 | 3,00289 | 0,91731 | 28,83709 | 1402 |
| 16 | 16 | 8,52814 | 6,00818 | 2,51996 | 30,43974 | 3037 |
| 16 | 64 | 13,13867 | 8,84936 | 4,28931 | 32,20909 | 4145 |
| 16 | 128 | 14,65409 | 9,85965 | 4,79444 | 32,71422 | 4882 |
| 21 | 1 | 0,41759 | 0,35339 | 0,06420 | 27,98398 | 70 |
| 21 | 4 | 4,61791 | 3,42311 | 1,19479 | 29,11457 | 1402 |
| 21 | 16 | 10,95823 | 7,38979 | 3,56844 | 31,48822 | 3037 |
| 21 | 64 | 18,27352 | 11,58163 | 6,69189 | 34,61167 | 4145 |
| 21 | 128 | 21,11164 | 13,20431 | 7,90733 | 35,82711 | 4882 |

En L=21 y D=128 quedan **1 182 410 661 394 432 unidades nuevas** de 14 953 358 137 753 600. La unión exacta es 2615896216379/7301444403200. Al incorporar las reducciones anteriores de Ratón y Leonas se obtiene 209544383137385/211106232532992 de todos los positivos, aproximadamente 99,26016 %. La base 1 no cambia la densidad. La población restante sigue siendo infinita.

## Control independiente

El [primer cálculo](control_desplazados.py) retrocede un paso por vez, propaga los dos sitios durante L pasos y agrupa las salidas compatibles con cada X. El [segundo](verificar_desplazados.py) retrocede por el último impar, aplica dos tablas de iterados para las dos mitades de L y reparte los W de salida sobre X por inversión modular. Reconstruye el corte 19 desde los posibles menores. Las dos cuentas coinciden en los [diez cruces](cruce_desplazados_20261215.jsonl). Se guardan como `cruce_desplazados` en `fase3conteos`. El índice es L y el plazo de la tabla codifica D en unidades del sitio.

Desde esta carpeta se usa Python con NumPy y la [lista de padres](RAMA_IMPAR.md#reproducción) en pendientes.txt.

    python3 -B control_desplazados.py --salida . --largos 16 21 --radios 1 4 16 64 128
    python3 -B verificar_desplazados.py --salida . --pendientes pendientes.txt --radio 128 --largos 16 21

El siguiente problema es separar dos dificultades. ¿Hay distancias que nunca permitan una reunión con el mismo peso? Si toda distancia sirve para alguna lectura, ¿cómo asegurar que esa lectura coincide con el origen cuya reducción falta?

La [cota de dos pasos por cifra](DOS_POR_CIFRA.md) permite cerrar cualquier distancia en alguna clase. Los [radios mínimos](RADIOS_MINIMOS.md) permiten medir el encuentro donde faltaba un visitante inicial de radio 128.
