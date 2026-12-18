# Método y evidencia de la revisión

[Volver al informe](INFORME.md)

## Criterio de fase 3

Para cada padre r de la lista de QuinceMenos, la unidad es un parámetro entero t ≥ 0 en n = r + 589824t. La densidad de una propiedad es el límite de la fracción entre los t de 0 a N−1 cuando N crece. Una cobertura estrictamente parcial sigue dejando abierto el cuantificador universal, aun si la fracción restante fuese de densidad cero.

### C · Qué debe probarse

El laboratorio exige encontrar un m positivo menor que n y dos tiempos i, j ≥ 0 con Tⁱ(n) = Tʲ(m). Si se cumple para cada n ≥ 2, la inducción fuerte da la llegada a 1. Sólo se retira un padre cuando se cubren todos sus t.

En la [salida de Cota](evidencia/Cota.txt), `Cota.reduce` conserva esta obligación para los t que pasan un filtro. Sea X = T¹⁶(n). Se cuentan los 8.176 valores de X a T⁸¹⁷⁵(X) que son impares. Si hay menos de 5.153, `Cota.cae` prueba un descenso propio a más tardar en el paso 8.192 de n. Para cada r, `Cota.porcentaje` prueba que el filtro conserva una fracción menor que 10⁻¹²¹ de los t módulo 2⁸¹⁷⁶. El cálculo binomial da aproximadamente 2,79641373 × 10⁻¹²⁴. El filtro conserva también miembros que pudieron bajar antes.

### B · Qué se traslada

Para los padres compatibles, X = 3q−1 con q = q₀ + 531441t y 27q < 25n. El inverso de 531441 módulo 131072 es 95505. A cada posición i de la [lista de ramas](controles/Ramas.lean) corresponde un resto de t dado por 95505(i−q₀) módulo 131072. La equivalencia entre las dos coordenadas se comprueba en [Revision.lean](controles/Revision.lean). La clave de orden utilizada para probar que los padres son distintos sigue el recorrido del árbol de residuos del laboratorio.

La regla IPP usa Y = T³⁰(n) = 8k+5. Se obtiene T³(Y) = 3k+2 = T(2k+1). En las clases certificadas m = 2k+1 es estrictamente menor que n. Para cada padre se compara la posición módulo 16384 con las etiquetas del piloto de ese mismo padre. Se comprueba la huella del perfil histórico. Si el piloto ya tenía el centro o el lado que se elige, se excluye esa posición al contar la ganancia. En el resto se descuenta la parte cubierta por la condición ternaria.

### A · Cuánto se añade

En 212383 hay 3.791.597 restos ternarios libres de 3¹⁴. La coprimalidad de 3¹⁴ y 2¹⁷ permite cruzarlos con cada posición IPP por el teorema chino del resto. La ganancia neta en el piloto es

    467 × 3791597 / (131072 × 3¹⁴) = 1770675799 / 626913312768.

El [control por padre](controles/contraste_local.py) vuelve a comprobar las huellas de los diez perfiles. Descompone cada posición por el lado que se activa y verifica el cruce a 33 recorriendo los 131.072 restos de t. Las etiquetas sin decidir cuando termina el plazo pesan la mitad por la paridad del incremento y la suma de la cola geométrica. La distinción entre ganancia y aplicabilidad es esencial para 325567.

## Cálculo del cruce a 8.192

Fijamos el plazo H del mapa T. El peso w en el instante j es el número de entradas impares desde el tiempo 0 hasta j−1. El factor lineal de la rama es 3ʷ / 2ʲ. El [control de descensos](controles/descensos.py) verifica que el primer cruce por debajo de uno y la primera caída coinciden para estos padres hasta H = 8192. Al primer cruce todos los factores anteriores son al menos uno y la constante afín queda acotada por w/3. Para cada j se toma el mayor w con 3ʷ < 2ʲ. El máximo de la cota entera suficiente para n se alcanza en j = 7863 y vale 2.308.290. Se rehicieron los controles de los 26.607 inicios inferiores de la lista. El último primer descenso ocurre en 224. [Resultados](evidencia/descensos.txt) y [contraste](evidencia/contraste.txt).

Tras el paso 16, el incremento de X al subir t en una unidad es impar. Agregar 2ⁱ al parámetro conserva i letras de paridad y cambia la siguiente. Por inducción, las palabras de longitud H−16 se corresponden biunívocamente con los residuos de t módulo 2^(H−16). Cada uno tiene el mismo peso.

Sea Fⱼ(w) el número de continuaciones desde j que permanecen sin caída hasta H, condicionadas a que el prefijo anterior siga en pie. Si 3ʷ < 2ʲ, Fⱼ(w) vale cero. Si el corte es admisible, F_H(w) vale uno y para j < H se suman Fⱼ₊₁(w) y Fⱼ₊₁(w+1). En 212383 la fracción sin descenso es F₁₆(11) / 2^(H−16).

El [cálculo hacia atrás](controles/cruce_plazo.py) separa las etiquetas del piloto en el paso 30. Para el centro de tipo 1 decide el bit inmediato. Para el tipo 2 se suman las posibilidades según la longitud de la racha inicial de impares hasta el primer par. Si no se llega a leer el bit decisivo, cada lado sigue pesando 1/2. Al final se multiplica por 3791597 / 3¹⁴, pues cada refinamiento binario finito conserva la proporción de residuos ternarios. Para la decisión sin plazo, el error de truncar tras s impares queda acotado por 2⁻ˢ.

Las 467 posiciones IPP tienen peso 21 al paso 33 y ningún cruce anterior. La ganancia dentro del conjunto que sobrevive al piloto y al plazo H ≥ 33, como fracción de todos los t del padre, es

    467 × F₃₃(21) × 3791597 / (2^(H−16) × 3¹⁴).

El [segundo cálculo](controles/cruce_directo.py) prolonga la función `marcha` del [piloto](controles/piloto.py) hasta 8192 y propaga hacia delante la fila de peso 21 desde 33. Se comparan fracciones exactas antes de redondear. Las [cuatro fracciones](evidencia/fracciones_8192.txt) tienen un numerador y un denominador por línea. En orden son los que no han bajado (V), los que además siguen sin certificar en el piloto (P), la ganancia adicional de IPP sobre P (E) y el resto R = P−E. El porcentaje 45,19715 se obtiene con 100(V−R)/V y 0,25201 con 100E/P.

## Una progresión que pasa los filtros

Para n = 212383 + 589824t, tome q = 191362 + 531441t. Sea t₀ la solución mínima no negativa de

    t₀ ≡ 414                  (mod 3¹⁴)
    191362 + 531441 t₀ ≡ 2⁸¹⁷⁶ (mod 2⁸¹⁷⁸).

Existe y es única módulo 3¹⁴ · 2⁸¹⁷⁸ por coprimalidad. En [Borde.lean](controles/Borde.lean) se fija su valor hexadecimal exacto. Para todo v ≥ 0 se toma t = t₀ + 3¹⁴ · 2⁸¹⁷⁸v. Lean verifica que los parámetros crecen estrictamente y que q = 2⁸¹⁷⁶(1+4k) con k entero no negativo. Desde X = 3q−1 se siguen 8.176 entradas impares. Se comprueban también los 16 pasos iniciales. En consecuencia, no hay descenso hasta 8.192 y se pasa la criba de peso.

Lean comprueba además que q módulo 131072 es cero, ausente de la lista IPP, que t módulo 16384 es 12894 y que T⁸¹⁹²(n) módulo 4 es 2. En 30 quedan 8.162 impares seguidos. El primer par es seguido por un impar, con lo cual el piloto elige el derecho. En la posición 12894 sólo había un testigo izquierdo. El resto 414 tampoco tenía certificado en la tabla ternaria. La lectura de las tablas y esa interpretación lateral se validan por separado de Lean. [Axiomas](evidencia/Borde.txt) · [Cotejo](controles/control_borde.py) · [Salida](evidencia/control_borde.txt).

El ejemplo demuestra un límite de esta combinación concreta. No afirma que falten otros enlaces o que algún natural evite el 1.

## Alcance del certificado de visitas

[Certificado.lean](../victus2_20261218/lean/Certificado.lean) importa `Level.Descent.Thresholds.Visits`. La primera revisión identificó 1.579 fuentes en el manifiesto original. [El control aritmético](controles/control_numerico.py) reconstruye la caminata positiva, las nueve cotas numéricas y la cola binomial a partir de las [cotas registradas](../victus2_20261218/evidencia/cotas.txt). La implicación entre el coste de esa caminata y las visitas depende de los lemas externos verificados en la [segunda revisión](../victus2_20261218/INFORME.md).

Si se da por válido el certificado de visitas en toda progresión fija, el mismo límite se aplica a las posiciones libres del piloto. Se trunca la decisión de lado, se usa el límite común en cada una de las progresiones finitas resultantes y se hace tender el error a cero. Para una fracción libre e = 10601305212 / (2 · 6¹⁴) y una densidad de visita p, la cota inferior de cobertura es 1−e(1−p). Los inicios inferiores al umbral que no aportan descenso por esa sola visita forman un conjunto finito. El cálculo da más de 99,99330351 % para R = 565 y más de 99,99777460 % para R = 640. Estas cotas condicionales no se suman a los filtros de plazo.

## Reproducción

La revisión inicial se hizo con el laboratorio en `05ea14b3f9be9654ae2f544716d00a2327ede7ae`. Para repetirla basta una copia de la versión actual con Bash, Python 3.10 o posterior, sha256sum y Lean 4.32.2. Ejecutar desde esta carpeta con las comprobaciones de Python activadas.

```bash
sha256sum --quiet -c SHA256SUMS
bash comprobar.sh
```

El [control](comprobar.sh) lee la [lista de padres](../padres_tres_20261215.txt) y las fuentes locales, genera cinco tablas en un directorio temporal, comprueba sus [huellas](evidencia/tablas.sha256) y compara las salidas de Python y Lean. La [salida de referencia](evidencia/reproduccion.txt) corresponde al conjunto local.
