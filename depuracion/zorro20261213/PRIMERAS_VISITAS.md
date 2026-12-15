# Gatas y Ratón · Cuándo llega la primera visitante

14 de diciembre de 2026 · [Método de Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Plazos óptimos](PLAZOS_FUSION.md) · [Tabla en SQLite](VARIACIONES.md)

**Con j≤i, pasar de uno a tres pasos o de cinco a quince conserva la primera fecha de visita física.** Lean lo prueba para cualquier fusión equilibrada bajo el techo 17n/2 con suelo izquierdo n. Si se permite j>i, sólo tres fechas pueden aportar una primera visita nueva hasta J=15. Son 0, 1 y 4. La comparación cambia al quitar la restricción incluso manteniendo fija una sola clase binaria de primera fusión.

## Dos relojes

En enteros positivos, T(x)=x/2 para x par y (3x+1)/2 para x impar. Se sigue tras 1. A fecha i, xᵢ=Tⁱn, yᵢ=Tⁱ(n+1). Los pesos pᵢ y qᵢ cuentan entradas impares en [0,i). Hasta H inclusive se pide xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n. En H se exige x_H=y_H y p_H=q_H.

Hay visita física hasta el corte K si Tʲu=xᵢ para algún entero 0<u<n e índices 0≤i≤K y 0≤j≤J. La versión restringida exige además j≤i. Para cada K≤H el [teorema de las primeras visitas](PrimerasVisitas.lean) da

    visita restringida con J=1  ⇔ visita restringida con J=3,
    visita restringida con J=5  ⇔ visita restringida con J=15.

Ambas equivalencias son acumuladas. Una visitante más larga puede llegar a un sitio concreto que la más corta no alcanza. La inclusión de presupuestos da todas las comparaciones intermedias. La visita de prefijo exige además una misma fórmula afín válida en toda la progresión binaria correspondiente a i. Para ella la [transferencia en Lean](ESCALA_PREFIJO.md) alcanza K≤1617916032 con H arbitrario.

## Qué cambia si se permite j mayor que i

La [reducción de Lean](VisitaLibre.lean) usa sólo n≡1989627 módulo 2²¹, condición forzada por la fusión bajo el marco anterior. Para todo corte K y todo J≤15, la visita libre equivale a la unión de la restringida con una visita libre hasta K en alguna fecha de la siguiente lista.

| Presupuesto | Fechas que hay que añadir |
|---|---|
| J≤6 | 0 |
| 7≤J≤15 | 0, 1, 4 |

Además, con j≤i no hay visita hasta 21 inclusive para ningún n de esa congruencia. La lista es suficiente, sin exigir que cada fecha aporte para cada J. Para J=15 las tres aportan.

## Tabla A/B/C/D

A y B cuentan la fórmula en los cortes inicial y final. C y D cuentan la unión de la fórmula con la regla que se añade. En las tres primeras series se compara en cada H sobre clases de primera fusión con el mismo peso módulo 2ᴴ. Se exige j≤i. La fórmula física recibe uno o cinco pasos y la ampliación tres o quince. Para J=4 se compara la fórmula afín con la visita física. Se muestran algunos de los [cruces almacenados](VARIACIONES.md).

En las tres últimas series se permite j>i en ambas reglas. Se fija H=107 y n=6190647521217374363920795327483+2¹⁰⁷t. En esta clase todas las visitas restringidas con 1≤J≤15 empiezan en 66. Se toma un voto por cada t en un período completo de las decisiones tempranas. N vale 9, 2187 o 19683 según se admitan hasta 3, 12 o 15 pasos. El índice guardado en `fase3clases` es t. Las comparaciones se hacen dentro de cada fila.

| Reglas | H | N | Inicial | Final | A | B | C | D | Quedan al inicio | Quedan al final |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Física 1/3 | 164 | 3002966497 | 26 | 112 | 0 | 3002881684 | 0 | 3002881684 | 3002966497 | 84813 |
| Física 1/3 | 164 | 3002966497 | 26 | 159 | 0 | 3002960479 | 0 | 3002960479 | 3002966497 | 6018 |
| Física 1/3 | 164 | 3002966497 | 26 | 160 | 0 | 3002966497 | 0 | 3002966497 | 3002966497 | 0 |
| Afín y física 4 | 164 | 3002966497 | 26 | 111 | 0 | 3002963341 | 0 | 3002963341 | 3002966497 | 3156 |
| Afín y física 4 | 164 | 3002966497 | 26 | 112 | 0 | 3002966497 | 0 | 3002966497 | 3002966497 | 0 |
| Física 5/15 | 164 | 3002966497 | 26 | 66 | 40894671 | 3002705985 | 40894671 | 3002705985 | 2962071826 | 260512 |
| Física 5/15 | 164 | 3002966497 | 26 | 111 | 40894671 | 3002965297 | 40894671 | 3002965297 | 2962071826 | 1200 |
| Física 5/15 | 164 | 3002966497 | 26 | 112 | 40894671 | 3002966497 | 40894671 | 3002966497 | 2962071826 | 0 |
| Libre 1/3 | 107 | 9 | 0 | 65 | 3 | 3 | 4 | 4 | 5 | 5 |
| Libre 1/3 | 107 | 9 | 0 | 66 | 3 | 9 | 4 | 9 | 5 | 0 |
| Libre 5/12 | 107 | 2187 | 0 | 1 | 972 | 972 | 1013 | 1028 | 1174 | 1159 |
| Libre 5/12 | 107 | 2187 | 0 | 4 | 972 | 972 | 1013 | 1055 | 1174 | 1132 |
| Libre 5/12 | 107 | 2187 | 0 | 65 | 972 | 972 | 1013 | 1055 | 1174 | 1132 |
| Libre 5/12 | 107 | 2187 | 0 | 66 | 972 | 2187 | 1013 | 2187 | 1174 | 0 |
| Libre 5/15 | 107 | 19683 | 0 | 1 | 8748 | 8748 | 9145 | 9315 | 10538 | 10368 |
| Libre 5/15 | 107 | 19683 | 0 | 4 | 8748 | 8748 | 9145 | 9755 | 10538 | 9928 |
| Libre 5/15 | 107 | 19683 | 0 | 65 | 8748 | 8748 | 9145 | 9755 | 10538 | 9928 |
| Libre 5/15 | 107 | 19683 | 0 | 66 | 8748 | 19683 | 9145 | 19683 | 10538 | 0 |

Con J=15, en la fecha 0 ya se tienen 397 éxitos exclusivos frente a cinco pasos. En 1 se añaden 170 y en 4 otros 440. En 65 siguen siendo 1007. En 66 la regla corta cubre por sí sola todo el período. En H=164, con j≤i y presupuesto de cinco o quince, a fecha 111 todavía faltan 1200 clases y en 112 ya no falta ninguna.

## Por qué basta mirar una rama

En el sitio xᵢ₊₁ las inversas son 2xᵢ₊₁ y, si xᵢ₊₁≡2 módulo tres, (2xᵢ₊₁−1)/3. Si el paso final de la visitante tiene la misma paridad que xᵢ, la inyectividad de esa rama obliga a pasar por xᵢ. Se obtiene una visita una fecha antes con un paso menos. La condición j≤i se conserva al restar uno a ambos relojes. Por tanto, una **primera** visita sólo puede usar la otra rama.

El [control de inversión](CortaInversa.lean) parte de x≡t módulo 3ᵈ y 500x≥l n. Una inversión par lleva al resto 2t y cota inferior 2l. Una impar con d positivo requiere t≡2 módulo tres y lleva al resto (2t−1)/3 módulo 3^(d−1). Si d=0 se admiten ambas ramas. En la inversa impar se usa ⌊(2l−1)/3⌋ como nueva cota, válida porque n≥500. Si no existe visita corta, en las primeras profundidades hasta su presupuesto se puede aumentar la cota inferior a 500. Más allá del presupuesto corto se comprueba que se mantiene al menos 500 sin imponerlo.

**Primeras 21 fechas.** Desde n≡1989627 módulo 2²¹ se conocen las paridades y el resto de xᵢ módulo 3^pᵢ. La pendiente da una cota inferior ⌊500·3^pᵢ/2ⁱ⌋. La comprobación de la rama distinta funciona hasta max(15,i) inversiones, salvo en las fechas 1 y 4 donde se comprueban seis. Esto basta para excluir por inducción toda visita restringida anterior a 22. Para una visita con j>i, se quitan los pasos finales comunes. Si no se llega a la fecha 0, la primera separación sólo puede ocurrir en 1 o 4, con más de seis pasos. Esta parte no necesita el techo una vez fijado el resto de 21 cifras.

**Resto de las fechas.** Se usan los estados de [encierro](Encierro.lean) con z=1+p−q, c=y−3x para z=0 y c=3^(z−1)y−x en los demás casos. Se añade el resto izquierdo y un intervalo para 500x/n. En 21 se parte de (2,4), intervalo [1140,1141] y x≡4537745 módulo 3¹⁴. Para el bit izquierdo a el resto avanza multiplicando 3ᵃx+a por el inverso de dos módulo 3ᵈ.

Hay tres salidas directas que contradicen la ausencia de visita corta, según lo que permita el presupuesto.

| Pasos | Sitio x | Cota suficiente | Visitante |
|---:|---|---|---|
| 1 | 3s+2 | 500x≤750n | 2s+1 |
| 4 | 27s+20 | 500x≤843n | 16s+11 |
| 5 | 81s+20 | 500x≤1265n | 32s+7 |

Las demás salidas deben ser incompatibles con la fusión o bien conservar una fila y superar el control de inversión. Las [tablas](CapasDatos.lean) reúnen 171 filas módulo 81 para comparar 1 y 3, y 319 módulo 6561 para comparar 5 y 15. El núcleo comprueba [el cierre](CapasVisita.lean) y [la inducción](PrimerasVisitas.lean) hasta el corte marcado. En el [control independiente](control_capas.py) se invierte una palabra completa con la identidad 2ʲx=3ᵃu+C y se cotejan las cotas y las congruencias del numerador. [Resultados](evidencia_capas.txt).

## Qué se comprueba en las clases de primera fusión

Para cada prefijo de i cifras, r=n mod 2ⁱ, X=Tⁱr y p=pᵢ. En una palabra inversa de j pasos con a impares y a≤p, la candidata toma la forma

    m + b t,    b = 2ʲ·3^(p−a),    Tʲ(m+bt) = Tⁱ(r+2ⁱt).

Una vez que la palabra da un entero m positivo, existe una visita en algún levantamiento si m<r **o** b<2ⁱ. La misma palabra da una visita en todos si m<r **y** b≤2ⁱ. En cada fecha se distinguen ambas pruebas. Si coinciden las primeras fechas, se conoce la de cada levantamiento de ese prefijo. El cotejo hasta cinco pasos se hace por inversión directa y hasta quince por residuos de la visitante. Desde 21 se tiene p≥14. Si a>p sólo queda la palabra de quince impares y ésta requeriría X≡−1 módulo 3ᵖ, descartada por el control en cada prefijo afectado.

El [cálculo](control_capas_fase3.py) lee `fase3ramas` de [afirmaciones.db](../../afirmaciones.db) y recorre 503734 prefijos distintos desde 21, incluidos los 39258 terminales. En todos los terminales coinciden las primeras fechas física y afín para J=1,3,4,5. Por la segunda inversión y la inclusión entre la regla física y la de prefijo se obtiene la coincidencia para todo J de 1 a 15. La [partición física](fisicas_20261214.jsonl) agrupa por vector de fechas. El [censo extendido](ESCALA_PREFIJO.md#censo-y-preguntas-de-fase-3) llega a H=256. Queda abierta la transferencia para cortes K sin cota.

## Cómo se cuentan las visitas libres

Para i=0,1,4 se tiene 2ⁱxᵢ=3ᵖn+U con p y U fijos. En cada palabra de j>i pasos se escribe 2ʲTʲu=3ᵃu+C. Igualar los sitios y exigir que u sea menor da

    3ᵃu = A n + b,    A=2^(j−i)·3ᵖ,    b=2^(j−i)U−C,
    (3ᵃ−A)n > b.

Para cada palabra hasta quince pasos se comprueban la positividad y el signo de la desigualdad a partir del mínimo 1989627. En las candidatas a>p y se exige 3ᵖ divisor de b. La integridad de u fija una clase de n módulo 3^(a−p). Como 3ᵃ es impar, también queda impuesta la clase binaria de u que corresponde a esa palabra.

Se asigna a cada resto módulo 3ᴶ la primera fecha temprana disponible, se comprueba la periodicidad y se descarta el período ternario inmediatamente menor. Para J=3,12,15 bastan respectivamente 2,7,9 cifras ternarias. Para J=1 en fecha 0 sirve n≡2 módulo tres. Para J=3,4,5 se añade n≡4 módulo nueve. Los recuentos en 0, 1 y 4 valen para toda la clase de 21 cifras. En la [muestra de un período completo](capas_20261214.jsonl) se vuelven a calcular mediante inversión física directa. Como 2¹⁰⁷ es invertible módulo tres, los t recorren el período sin dar preferencia a ningún resto. La fecha de cierre 66 en la tabla pertenece a la clase de H=107 escogida. [Salida](evidencia_capas_fase3.txt).

## Verificación

Lean 4.32.2 comprueba CortaInversa, CapasDatos, CapasVisita, PrimerasVisitas y VisitaLibre, en ese orden tras UnaVisita y VisitaCinco. El cierre de las tablas no requiere axiomas. Los demás `#print axioms` usan a lo sumo propext, Classical.choice y Quot.sound. Los conteos de clases y la reducción de períodos se verificaron con enteros en Python. Para reproducir desde esta carpeta con la base ya generada se puede ejecutar

```bash
python3 -B control_capas.py --salida /tmp/CapasDatos.lean
python3 -B control_capas_fase3.py --base ../../afirmaciones.db --salida /tmp/capas.jsonl --ramas /tmp/fisicas.jsonl
python3 -B consultar.py --abcd --serie abc_libre_quince
python3 -B verificar_variaciones.py --solo-base
```
