# Ratas, Zorras y Leonas · Cajas mínimas y fórmulas de salida

[Recorrido del Zorro](RECORRIDO.md) · [Primeras fechas](VIGENTES.md) · [Llegadas tardías](EMPALMES.md) · [Último 00](COLAS.md) · [Tablero](VARIACIONES.md)

**El instante de la fusión puede alejarse sin límite. En las tres cajas mínimas que la permiten sin 00, la última visita al borde superior fija los últimos 34, 22 o 22 pasos y el valor final como función afín de un entero.** Hay una cuarta fórmula para regresar a vecinos. Las cotas de existencia están certificadas en Lean. La afirmación sobre los últimos pasos combina el argumento siguiente con un cálculo exacto finito.

## Dominio y resultado

Se itera T(x)=x/2 si x es par y (3x+1)/2 si es impar, aun después de 1. Desde (n,n+1), n positivo, comparar x,y al mismo tiempo i. Los pesos p,q cuentan impares de cada lado en tiempos 0,…,i−1. Poner k=|p−q|. Si k>0 llamar v al sitio de menor **peso** y escribir el otro como 3ᵏv+c. Si k=0 poner c=|x−y|. Una caja (K,C) exige k≤K, |c|≤C en todos los tiempos, incluidos los extremos. Las cotas son enteras y se admite ∞.

Prohibir 00, dos entradas pares simultáneas. Sólo cuentan sucesos a tiempo positivo. Una fusión equilibrada es igualdad de sitios y de pesos. Un retorno equilibrado exige pesos iguales y distancia uno. Estudiamos la primera llegada a cualquiera de los dos destinos. El retorno de dos pasos G se da para n≡1 módulo 4 y se excluye al pedir retorno largo. Si los sitios coinciden con pesos distintos, esa diferencia persiste, luego no se puede llegar a ninguno de los destinos.

**Existe retorno largo exactamente cuando K≥7 y C≥3563. Existe fusión exactamente cuando cabe alguna de las tres últimas filas**. Lo mismo vale exigiendo n impar y Tⁱ(n)≥n hasta la llegada. Cada testigo sirve para n=r+2ʰt con cualquier entero t≥0. h y s son plazo y peso final común de ese ejemplo. No se afirma minimalidad de h.

| Llegada | K | C | h | s | r |
|---|---:|---:|---:|---:|---:|
| Retorno | 7 | 3563 | 60 | 40 | 959084733073588219 |
| Fusión | 7 | 53207 | 90 | 60 | 142534660967186734317043707 |
| Fusión | 8 | 43649 | 72 | 49 | 4258911525195158126587 |
| Fusión | 9 | 40445 | 76 | 52 | 23406284542013511565307 |

[Los testigos](TestigosCajas.lean) usan el transporte de ambos sitios por potencias de tres. [Los empalmes](EMPALMES.md) conservan estas cuatro cajas y dan plazos sin cota, incluso sin retorno previo.

## Cómo excluir todo plazo

Usamos los estados de [Leonas](../../cadenakc.lean), la torre de [Ratas](../../torredeladeuda.lean) y la restricción de [Cabras](../../cabras.lean). Tras al menos un impar el sitio es unidad módulo 3, porque el último paso impar entrega 2 módulo 3 y las divisiones posteriores preservan la unidad. Así, k>0 implica 3∤c.

En la fusión el paso desde sitios distintos es mixto. Antes los pesos difieren en uno y el sitio de mayor peso es 3v+1. El estado necesario es (1,1). Para un retorno, 11 daría una diferencia múltiplo de tres. El paso mixto requiere (1,3) o (1,−1), y Cabras elimina el primero. Al retroceder una vez más desde (1,−1), 11 exigiría (1,0). Un paso mixto procede de vecinos equilibrados o de (2,1). La primera opción sólo deja G cuando se pide primer retorno.

Desde (1,1) o (2,1) se retrocede mientras quepan las coordenadas. Para k,c positivos los padres sin 00 son

    (k+1, 2c+3ᵏ)
    (k−1, (2c−1)/3)   y   (k, (2c+3ᵏ−1)/3)   si c≡2 mod 3.

Salen de aplicar T a los dos sitios con las tres paridades posibles. Se eliminan los padres imposibles por Cabras. En las seis tablas siguientes todos los padres que quedan tienen k,c positivos y siguen en la tabla. Por inducción ningún camino que empiece con pesos cero puede entrar. Sólo se necesita el límite sobre k y c en estados con k>0 y c positivo. Esta observación permite trasladar la prueba a cajas con límites más amplios en la parte negativa.

| Raíz | K | C | Estados positivos |
|---|---:|---:|---:|
| (1,1) | 6 | ∞ | 30 |
| (1,1) | 7 | 53206 | 384 |
| (1,1) | 8 | 43648 | 1519 |
| (1,1) | ∞ | 40444 | 2290 |
| (2,1) | 6 | ∞ | 216 |
| (2,1) | ∞ | 3562 | 252 |

[Historia y barrera](Cajas.lean) formaliza la inducción para dos trayectorias sincronizadas desde pesos cero. [Las tablas](LimitesCajas.lean) se comprueban en el núcleo de Lean. El cero como límite en el código representa ∞. En conjunto, las exclusiones y las cuatro clases prueban las equivalencias por monotonía. El [control independiente](control_cajas.py) parte de los destinos con signo y coteja los seis conjuntos. No se usa una estimación de tasa de retorno del grafo entero.

## De la última visita a la fórmula

En cada caja mínima, la prueba de exclusión para C−1 obliga a tocar **c=C con k positivo**. Tomar la última vez. En las filas de retorno y de fusión con C=40445 se puede liberar K. Al retroceder desde la raíz por la tabla de C−1 y admitir un padre con c=C, aparece exactamente un estado de borde. Desde él hasta la raíz hay un único camino dentro de la tabla, comprobado paso a paso por [control_bordes.py](control_bordes.py). Se añaden los pasos forzados desde la raíz al destino. El [resultado](evidencia_bordes.txt) da esta tabla.

| (k,c) de borde | Pasos ℓ que faltan | Resto a | Peso añadido s al lado v | z | z′ |
|---|---:|---:|---:|---:|---:|
| (7,3563) | 11 | 251 | 9 | 2429 | 2428 |
| (7,53207) | 34 | 10785205985 | 22 | 19700452259 | 19700452259 |
| (8,43649) | 22 | 56889 | 16 | 583928 | 583928 |
| (9,40445) | 22 | 3380927 | 17 | 104096825 | 104096825 |

El camino prescribe las paridades del lado v. Hasta el último paso k>0, por lo que el lado de menor peso conserva su identidad. Un aumento de k exige entrada par de v, una disminución exige impar y un paso horizontal exige 11. Cada bit de paridad fija el bit libre siguiente del origen por coeficiente impar. Por tanto v=a+2^ℓt para un único resto a. Al aplicar físicamente T a (a,3ᵏa+c) se obtiene (z,z′). En general la salida, en ese orden, es

    (z + 3ˢt, z′ + 3ˢt).

En efecto el otro lado añade s−k impares y partió con incremento 3ᵏ2^ℓt. Esta fórmula funciona localmente para todo t≥0. La posibilidad de alcanzar ese v desde vecinos es otra condición. No hemos clasificado los prefijos que llegan al borde.

## El cambio de caja medido al mismo tiempo que el descenso

Para reproducir la comparación de [Pumas y Langostas](../../pinzacw.py) con los retornos de [Zorras y Ovejas](../../retornoslambda.py) usamos K=max(2,2j−1), C=3·4ʲ, j de 1 a 10. Se fijan quince recetas, cada una con peso 1/15. Sus plazos difieren. A tiempo t se detiene cada una en min(t,h). F exige 3ᵖ≥2ⁱ en el lado izquierdo en cada prefijo hasta allí y C en el tablero pide permanencia en la caja. G pierde F a dos pasos aunque el representante 1 siga en 1. F se refiere a la clase entera.

En el escalón 5, la pieza de 51 pasa 13 instantes fuera, del primero en 27 al último en 40, justo cuando baja. La de 52 sale sólo tres veces, entre 27 y 41, y conserva F. Ambas caben en el escalón 6. Con t=90, F cubre siete recetas. La caja admite una hasta j=5, seis en 6, once en 7 y quince desde 8. La intersección pasa por 0, 2, 5 y 7. [Evidencia](evidencia_cajas.txt) y [lote de clases](cajas_20261213.jsonl). Son frecuencias entre las recetas elegidas.

## Reproducir

Desde esta carpeta y con [Vigentes](VIGENTES.md) y sus importaciones compiladas en LEAN_PATH, usar un directorio temporal para los módulos nuevos.

    d=$(mktemp -d)
    export LEAN_PATH="$d:$LEAN_PATH"
    lean -o "$d/Cajas.olean" Cajas.lean
    python3 -B certificar_cajas.py --salida "$d/LimitesCajas.lean"
    cmp LimitesCajas.lean "$d/LimitesCajas.lean"
    lean LimitesCajas.lean
    lean TestigosCajas.lean
    python3 -B control_cajas.py --escalones 10
    python3 -B control_bordes.py

[Generador](certificar_cajas.py) · [Tamaños y máximos](evidencia_limites_cajas.txt). Lean 4.32.2, con las consultas de axiomas incluidas y sin sorryAx. El cálculo de los sufijos únicos y los tableros quedan fuera de la formalización.
