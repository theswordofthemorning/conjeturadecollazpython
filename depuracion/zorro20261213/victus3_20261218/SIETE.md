# Ratón y Leonas · De siete formas en el piloto a cuatro reglas compartidas

18 de diciembre de 2026 · [Cruce en 30](CRUCE30.md) · [Axiomas de Lean](evidencia/axiomas_siete.txt) · [Traslado](lean/TrasladoSiete.lean)

## 1. Identidad del piloto

Para T par x/2 e impar (3x+1)/2, escribimos P(t)=212383+589824t y X=T¹⁶P=574085+1594323t. En las ramas del [cruce](CRUCE30.md) quedan 3791597 de los 3¹⁴ restos de t después del paso 16. Ahora se pregunta por las primeras visitas adicionales en el paso 30 al añadir a lo sumo siete cifras ternarias de t.

Las [19 filas](lean/Siete.lean) (q,k,b,m,g,s,r) definen siete funciones Y=3ᵍX+s−r. Para **todo** u≥0 con t=b+3^q u, el socio candidato es m′=m+2^(16+k)u, con

    0<m′<P(t),    T^(16+k)m′=Y.

En q=5 se tiene k=11 y en q=7 se tiene k=14. El término candidato designa al menor cuya visita a Y está probada. Su encuentro con X debe justificarse por separado. El [control de las siete funciones](control/siete.py) reconstruye los cinco conteos por rama para q=0,…,7, descontando los certificados previos del paso 16. Las siete formas incluyen las visitas de un solo lado.

En q=7 los nuevos encuentros centrales se explican con sólo cuatro de esas filas. Cada socio se escribe m′=(16384 P(t)+C)/19683.

| Y | b | m | C | Ramas de 14 bits | Celdas tras paso 16 |
|---|---:|---:|---:|---:|---:|
| 9X−5 | 227 | 111625983 | −6115 | 3 | 6198 |
| 81X+202 | 807 | 396386047 | 12317 | 125 | 256500 |
| 9X+8 | 1538 | 755281919 | 797 | 110 | 225830 |
| 27X+53 | 1828 | 897661951 | 10013 | 117 | 200772 |

En las [355 parejas de restos](evidencia/siete.csv) intervienen [335 ramas binarias](evidencia/siete.txt), 315 con una regla y 20 con dos. Las 689300 celdas se cuentan en el módulo 2¹⁴·3¹⁴. Con la congruencia binaria t≡a mod 2¹⁴ y la ternaria t≡b mod 3⁷ se tiene T³⁰P(t)=T⁴⁴m′ en cada progresión completa, **incluidos** los casos que ya tenían otro testigo. [Directos.lean](lean/Directos.lean) verifica la lista y su aplicación mediante el núcleo.

Un ejemplo más corto de [Siete.rama](lean/Siete.lean), con b=807, vale para cada v≥0,

    t=237003+279936v,
    m′=116360503039+137438953472v,
    0<m′<P(t),    T²³P(t)=T³⁷m′.

Ese prefijo de siete bits basta para el encuentro. Es una fracción 1/279936 del piloto antes de descontar otras reglas.

## 2. Buscar los mismos encuentros en todos los padres

En un padre a poner n=a+589824t, y=T¹⁶a, w el peso de esos 16 pasos, X=y+3^(w+2)t. Para cada una de las cuatro formas Y=3ᵍX+d se separan dos tareas.

1. Se busca un resto b módulo 2187 y un m con 0<m<a+589824b tal que T³⁰m=3ᵍ(y+3^(w+2)b)+d y con w+9+g entradas impares. Entonces t=b+2187u da el visitante m′=m+2³⁰u de Y. El incremento de m′ es menor que el de n.
2. Se busca un prefijo x, 1≤x≤2ʰ, 1≤h≤14, para el que Tʰx=Tʰ(3ᵍx+d) y el peso del primero excede en g al segundo. La igualdad se conserva al sustituir x por X=x+2ʰv. Como la pendiente de X en t es impar, esa condición determina un único t mod 2ʰ.

Al unir las congruencias se obtiene una progresión infinita con **T^(16+h)n=T^(30+h)m′ y 0<m′<n**. El [lema general](lean/TrasladoSiete.lean) toma como hipótesis las dos verificaciones booleanas y la compatibilidad de X con el prefijo. El [generador](control/certificados7.py) convierte los datos en pruebas por `decide +kernel` de las dos listas. Lean 4.32.2 comprueba las 4175 [filas de visita](evidencia/transferencias.csv) y los 728 [prefijos](evidencia/prefijos7.csv). En las primeras las columnas son a,w,y,g,d,b,m y el número de m alternativos **contando el escogido**. En los prefijos son g,d,h,x. Se certifica el m guardado. La multiplicidad, la búsqueda exhaustiva en esos rangos, la unión de congruencias y el descuento de reglas previas son cálculos externos.

| Y | Padres con visitante | Filas | Prefijos | Restos de X mod 2¹⁴ |
|---|---:|---:|---:|---:|
| 81X+202 | 8 | 43 | 92 | 513 |
| 27X+53 | 116 | 792 | 128 | 906 |
| 9X+8 | 358 | 2040 | 306 | 1176 |
| 9X−5 | 187 | 1300 | 202 | 911 |

En la [unión](evidencia/traslado7.txt) hay 631 padres y 4172 pares distintos (a,b). Al extender los prefijos se obtienen 4322696 triples distintos (padre, t mod 2¹⁴, t mod 3⁷). Una misma clase puede satisfacer dos formas.

## 3. Aporte descontando lo anterior

[Python](control/traslado7.py) agrupa pasos pares en la inversión. [C++](control/neto7.cpp) enumera en sentido contrario las 8656937 palabras de longitud 30 y peso al menos 22. Para cada una resuelve por congruencias el valor de b y reconstruye m. Compara las filas, los mínimos y las multiplicidades y verifica por enumeración directa los prefijos de primera sincronización con pesos corregidos en las cuatro formas.

El descuento excluye en cada posición los casos con **centro o ambos lados** en 16 con 14 cifras de t, o bien en 30 con q cifras de t. Se hace antes de decidir los casos con un único lado. Tampoco se ha aplicado aún el resto de la criba al plazo 8192. Por ello las cifras siguientes no deben sumarse al [cruce de catorce cifras](CRUCE30.md) que ya incluye estas visitas.

| q en 30 | Padres con aporte | Triples a precisión 7 | Celdas a precisión 14 |
|---:|---:|---:|---:|
| 0 y 1 | 630 | 724816 | 1509295243 |
| 2 y 3 | 630 | 713366 | 1485565379 |
| 4 | 628 | 586287 | 1227017162 |
| 5 y 6 | 628 | 371486 | 776912751 |

[Totales](evidencia/neto7.txt) y [desglose por padre y resto](evidencia/neto7.csv). En el piloto la suma a q=6 se recompone como 3·2066+125·2052+110·2053+117·1716=689300. En general, para cada (a,b), el campo `fuera16` es el número de prolongaciones de b hasta 14 cifras que sobreviven al filtro de 16. Multiplicarlo por la suma de las tres columnas de q da las celdas restantes ganadas en ese par.

Reproducir con `bash comprobar.sh siete`. En estas cuatro formas se han ganado clases en cientos de padres, sin un certificado para todos los t de ningún padre. El contador de padres completos sigue en 6800 pendientes.
