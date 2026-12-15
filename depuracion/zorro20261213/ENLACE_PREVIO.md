# Ratón y Leonas · El plazo común de 25 pasos

15 de diciembre de 2026 · [Seis cifras en cualquier prefijo](PREFIJO_EN_PIE.md) · [Ocho niveles](NIVELES_EN_PIE.md) · [Evidencia](evidencia_enlace_previo.txt) · [Tabla por padre](enlace_previo_20261215.jsonl)

**En cada uno de los 6800 padres existe una progresión con enlace directo F en 25 pasos o menos y una espera arbitrariamente larga antes de bajar.** El plazo común 25 es el mínimo para esta pregunta con corte H≥16. La existencia hasta 25 está probada en Lean. La exclusión de plazos menores se comprueba mediante dos enumeraciones enteras.

Se usa T en positivos, x/2 para el par y (3x+1)/2 para el impar, continuando tras 1. En un padre r se toman los orígenes n=r+589824t. El reloj H del origen y el reloj J del visitante pueden ser diferentes. El peso wᵢ cuenta las entradas impares en los primeros i pasos. Se exige una fórmula afín en las progresiones de paso 9·2ᴴ y una trayectoria del origen que en cada prefijo hasta H tenga 3 elevado al peso mayor que 2 elevado al tiempo. Eso permite la [espera adicional](ANTES_DE_BAJAR.md). Para cada espera se puede escoger otra subclase.

## Tres formas de buscar el enlace

1. Los [ocho niveles](NIVELES_EN_PIE.md) dan un plazo común de 50. Se fija qué vecino debe visitar el menor en función de la racha inicial.
2. Una [regla por peso](ParesEnPie.lean) coloca primero el centro entre el origen y su doble. En la lista concreta se puede ajustar la racha y basta el paso 30.
3. Permitir cualquier visita afín admisible a Tᴴ(n) reduce el plazo común a 25. Se verifica también el posible inicio de una fórmula después del primer término de la clase.

### La regla que sólo usa el peso

Sea w=w₁₆(n) y j=⌊log₂(3ʷ)⌋−16. Se imponen j entradas pares a partir del corte 16. Para Z=T^(16+j)(n) se escogen s impares seguidos de dos pares. Se necesita que 3^(w+s)>2^(16+j+s+2). Al tomar s=3 sirve Z≡23 módulo 32 y al tomar s=4 sirve Z≡15 módulo 64. El visitante es (Z−1)/2. La clase se determina con el único parámetro t del origen, usando que T¹⁶(n) tiene pendiente impar en t. En los 6800 casos la condición Z≤2n ya vale en el primer término elegido y se conserva con el paso de la progresión.

| w | Padres | j | s | H=16+j+s+2 |
|---:|---:|---:|---:|---:|
| 11 | 2625 | 1 | 3 | 22 |
| 12 | 2465 | 3 | 4 | 25 |
| 13 | 1250 | 4 | 3 | 25 |
| 14 | 385 | 6 | 4 | 28 |
| 15 | 70 | 7 | 3 | 28 |
| 16 | 5 | 9 | 3 | 30 |

[El control de la fórmula](control_pares_en_pie.py) compara los dos sitios, el orden y las pendientes. La cota general con seis cifras y la prueba de que a veces hacen falta las seis se encuentran [aquí](PREFIJO_EN_PIE.md#por-qué-cinco-no-bastan).

## La primera fecha de F con espera

| H | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Padres cuya primera fecha es H | 1135 | 390 | 2245 | 300 | 70 | 2575 | 40 | 20 | 25 |

En los últimos 25 padres el testigo guardado tiene J=1 y m=(2T²⁵(n)−1)/3. Por ejemplo, en r=26623, n=42493951, m=36343441. Se reúnen en 54515162 a los pasos 25 y 1. El orden de las alturas es m<n<T²⁵(n).

**Control de las fechas.** Para cada r y H se fijan los restos del parámetro módulo 2^(H−16). Cuando un prefijo tiene pendiente menor que uno, toda cola suficientemente avanzada baja en ese prefijo. Por eso no sirve para la espera arbitraria en la clase. En los restantes se invierte el centro para buscar m, J y el paso B=2ᴶ·3^(w_H(n)+2−w_J(m)). Se comprueba que el exponente sea no negativo y B≤9·2ᴴ. Si B es estrictamente menor puede bastar esperar a que m sea menor. Los 6800 primeros testigos funcionan de entrada.

El segundo recorrido sólo tiene que descartar la fecha anterior en cada padre. F se prolonga a todos los cortes posteriores, y la espera arbitraria garantiza una extensión sin bajar hasta el corte que se desee comprobar. Para los 25 padres finales se descartan 6375 subclases que seguían por encima en 24, incluso permitiendo iniciar el enlace más lejos. Los [datos por padre](enlace_previo_20261215.jsonl) contienen [r,H,n,m,J,sitio,B,índice de espera para el menor].

[La tabla de plazos](plazos_adelanto_20261215.jsonl) cuenta **padres** con al menos una progresión hasta cada H entre 16 y 50. La comparación con los ocho niveles permite que los testigos sean distintos en el mismo padre. Por eso no se incorpora a la densidad de ganancias de la [copa de los radios](COPA_RADIOS.md).

## Reproducción

Usar la lista [pendientes.txt en el orden de Lean](RAMA_IMPAR.md#reproducción), un directorio temporal y LEAN_PATH con [AntesDeBajar](AntesDeBajar.lean) y sus dependencias.

    python3 -B control_enlace_previo.py --salida . --tope 30
    python3 -B verificar_enlace_previo.py --ruta . --pendientes pendientes.txt
    python3 -B control_pares_en_pie.py --ruta . --pendientes pendientes.txt
    python3 -B control_plazos_adelanto.py --ruta .
    python3 -B certificar_enlace_previo.py --ruta . --pendientes pendientes.txt --destino "$directorio/CertificaEnlacePrevio.lean"
    lean -s 65536 -j 2 "$directorio/CertificaEnlacePrevio.lean"

[Inversión por pasos](control_enlace_previo.py), [contraste por último impar](verificar_enlace_previo.py), [cruce por padre](control_plazos_adelanto.py) y [generador](certificar_enlace_previo.py). El teorema generado `RamaImpar.EnlacePrevio.todos` prueba la existencia para cada miembro de QuinceMenos.pendientes. El núcleo verifica la igualdad de las listas sin axiomas. El resultado completo usa propext, Classical.choice y Quot.sound con Lean 4.32.2.
