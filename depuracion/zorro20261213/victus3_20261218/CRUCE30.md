# Ratón y Leonas · Catorce cifras del parámetro en el paso 30

18 de diciembre de 2026 · [Piloto recibido](../victus_20261218/INFORME.md) · [Precios](PRECIOS.md) · [Identidades](SIETE.md)

## 1. Pregunta y unidades

En el piloto seguir T par x/2, impar (3x+1)/2, después de 1 inclusive. Escribir

    P(t)=212383+589824t,   X(t)=T¹⁶P(t)=574085+1594323t,   t≥0.

En j=16,30 se permiten los [tres sitios](../TRES_SITIOS.md), centro y, para c=y mod 3, lados (y−c)/3 y 3y+c. La reducción es a un menor que comparte la órbita. La llegada a 1 para todos los menores requeriría el resto de la inducción.

Se averigua cuánto gana mirar q=0,…,14 cifras ternarias adicionales de **t** en j=30, manteniendo las 14 cifras de t ya usadas en j=16. El [perfil del primer paquete](../victus_20261218/METODO.md#reproducción) en 2¹⁴ ramas binarias a=t mod 2¹⁴ deja 1613 ramas por tratar, 1183 sin visita, 420 sólo con izquierda y 10 sólo con derecha. Las demás están admitidas. La visita de un único lado certifica los parámetros donde el centro acaba eligiendo ese lado. Las cuentas se expresan sobre t módulo 2¹⁴·3¹⁴, incluso al ensayar q<14. En cada rama binaria el paso 16 previo elimina 991372 restos de t entre 4782969, todos por el centro, y deja 3791597.

## 2. Dos maneras de calcular el sitio

* [Búsqueda desde el objetivo](control/cruce30.cpp). Para t=a+2^(j−16)u el origen crece en 9·2ʲ por unidad de u y el sitio en 3^(w+2+δ), con w impares y δ=−1,0,1 según el sitio. Al invertir k pasos y consumir r impares, poner e=w+2+δ−r. Ya se han pedido q=max(0,−e) cifras ternarias de u. El candidato crece en 2ᵏ3^max(e,0) frente al incremento 9·2ʲ3^q del origen. Se acepta cuando la primera pendiente no excede a la segunda y la desigualdad de valores es estricta en el primer representante. En cada cruce estricto se comprueba ese borde. Para dejar la pendiente menor después de agotar las cifras hace falta un último paso inverso impar. En cada rama que pida q=14 se tiene k≤j+25. Se registra por sitio el menor q suficiente en cada resto, contando una vez las intersecciones.
* [Ecuación del origen](control/contraste30.py). Se agrupan los pares que preceden a cada inversión impar. Si se agota el término 3^(w+2+δ) sin visita, el sitio intermedio es U=(2ˡP(t)+c₀)/9 para algún l≥4. Una prolongación da 3^q m=2ᵏU−e₀ con e₀ entero conocido. Se resuelve su congruencia y se verifica la separación para las pendientes con aritmética exacta. Las listas de continuaciones comunes a todas las ramas se trasladan por el valor constante de U y se comparan como conjuntos de bits de restos ternarios.

Se cotejaron las [24195 filas de diez columnas numéricas de decisión](evidencia/cruce30.csv.gz) por [los dos cálculos](evidencia/contraste30.txt). Para cada q se parte en centro, ambos lados sin centro, izquierda sola, derecha sola, ninguno. Se guardan los cinco conteos íntegros y los cinco tras quitar los éxitos previos de j=16.

| q | Nuevos centros | Ambos sin centro | Ramas con ganancia directa |
|---:|---:|---:|---:|
| 0 a 6 | 0 | 0 | 0 |
| 7 y 8 | 689300 | 82896 | 373 |
| 9 | 1411136 | 162870 | 604 |
| 10 y 11 | 3221585 | 355425 | 769 |
| 12 y 13 | 4318590 | 467546 | 1238 |
| 14 | 5042333 | 539370 | 1309 |

[Totales](evidencia/cruce30.txt) y [ramas](evidencia/combinacion.txt). En q=5 ya hay 97131 celdas nuevas de izquierda sola, en cinco ramas. Al final se ganan 5581703 celdas por centro o terna completa. Si se deja decidir al bit futuro los casos de lado único, se gana en 1419 ramas.

## 3. Cruce con las pendientes hasta H

Usar además el ensayo de [Precios](PRECIOS.md) en cada fecha desde 16 hasta H, con a lo sumo D impares inversos al centro. D y q son presupuestos diferentes. Se recurre a una transferencia entera por el peso w y el residuo de TʲP(t) módulo 3^max(D,1). En esta prueba D≤6. La posición a fija tanto las paridades hasta 30 como los residuos pedidos, porque ya en 16 hay una variación múltiplo de 3¹³ al aumentar t. Los bits siguientes son equitativos e independientes de las cifras ternarias de t en densidad.

El [cálculo en GMP](control/coeficientes.cpp) vuelve desde H hasta 30. Por cada estado calcula el doble de las terminaciones que aún pasan la criba y qué parte de ese doble sigue viva si ya se tiene visita izquierda. Con visita derecha la fracción complementaria es la que sobrevive. En resto c=1 la izquierda se elige al tomar el bit par del centro, la derecha al tomar el impar. En c=2 ambos hijos conservan la terna. En el horizonte, la decisión no resuelta queda por mitades. Esto se sigue al leer la primera posición de resto 1, que llega tras el primer par si se comienza en resto 2. La racha infinita sólo de impares tiene medida cero. El denominador de las sumas ponderadas es 2^(H−15)3¹⁴, incluido el factor dos final.

En [combinar30.py](control/combinar30.py) se reconstruyen todos los coeficientes hasta H=128 en los casos de control mediante pares de enteros sin recorte de la zona de pesos. También se comprueba que q=0 reproduce las fracciones anteriores disponibles, incluidos los siete D de 8192. Las nuevas [fracciones exactas](evidencia/combinacion.csv) y [decimales](evidencia/combinacion.txt) miden la densidad relativa del piloto que queda pendiente por estas reglas.

| H | D | Resto previo | Resto con q=14 | Reducción relativa del resto |
|---:|---:|---:|---:|---:|
| 30 | 0 | 0,0676412831 | 0,0675725022 | 0,101685 % |
| 128 | 6 | 0,000277854871 | 0,000277677722 | 0,063756 % |
| 640 | 6 | 5,09461222·10⁻¹³ | 5,09156549·10⁻¹³ | 0,059803 % |
| 8192 | 3 | 2,12783857·10⁻¹²⁸ | 2,12657132·10⁻¹²⁸ | 0,059556 % |
| 8192 | 6 | 1,96516537·10⁻¹²⁸ | 1,96400703·10⁻¹²⁸ | 0,058943 % |

Un resto positivo en una criba finita deja trabajo para otra regla. La validez de la comparación de pendientes en este rango para el piloto se trata en [Precios](PRECIOS.md). El conteo completo en ambas direcciones es externo a Lean.

## Reproducción

`bash comprobar.sh cruce30` contrasta los dos métodos en 30. `bash comprobar.sh gmp30` usa la tabla comprimida para repetir las transferencias y el cruce con las pendientes. Admite GMP_PREFIX si se dispone de una biblioteca estática fuera del sistema.
