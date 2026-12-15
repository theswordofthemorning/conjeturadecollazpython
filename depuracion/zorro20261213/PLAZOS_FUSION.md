# Gatas y Ratón · Plazos óptimos antes de la fusión

14 de diciembre de 2026 · [Método](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Quinto paso](CINCO_PASOS.md) · [Tabla en SQLite](VARIACIONES.md) · [Teorema conjunto](PlazosFusion.lean)

**Cuatro pasos de la visitante permiten garantizar la visita 37 fechas antes.** Con uno, dos o tres pasos el último plazo que en el peor caso hace falta es H−4. Desde cuatro pasos es H−41. Ambos son óptimos entre las garantías de la forma i≤H−d con d constante. Una clase puede tener su primera visita mucho antes.

## Qué se garantiza

Para n entero positivo, T(x)=x/2 en pares y (3x+1)/2 en impares, incluso después de 1. Sean xᵢ=Tⁱn, yᵢ=Tⁱ(n+1) y pᵢ,qᵢ las cantidades de entradas impares en [0,i) en cada lado. Exigimos xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n en 0≤i≤H. H es la primera igualdad de sitios y se exige además p_H=q_H. Un retorno equilibrado a vecinos significa yᵢ=xᵢ+1 y pᵢ=qᵢ.

Una visita física al sitio izquierdo i usa un entero 0<u<n con Tʲu=xᵢ. Para un **certificado de prefijo** fijamos r=n mod 2ⁱ y pedimos enteros 0≤j≤min(i,J), 0<m<r, 0<b≤2ⁱ tales que para todo entero t≥0

    Tʲ(m+bt) = Tⁱ(r+2ⁱt).

Cada certificado da una visita física tomando t=⌊n/2ⁱ⌋. Los levantamientos no tienen por qué fusionarse. Las construcciones usan b=2ʲ·3^(pᵢ−a) con a entradas impares de la visitante. El teorema [Franjas.Plazos.optimo](PlazosFusion.lean) admite cualquier b en el intervalo indicado. Para J≥1 y d natural demuestra la equivalencia

    Todas esas primeras fusiones admiten un certificado en algún i con i+d≤H
    ⇔ d≤4 si 1≤J≤3, o d≤41 si J≥4.

El salto viene de los **dos extremos**. La visita de un paso se construye exactamente en H−4. La visita de cuatro se garantiza a más tardar en H−41 y antes de cualquier retorno positivo equilibrado. Las dos cotas de existencia siguen valiendo si se usa una fusión equilibrada posterior y se impone el mismo marco hasta ella. El margen de 41 para J arbitrario usa j≤i. Para la visita física con j>i hay un contraste separado abajo. Nada aquí resuelve los recorridos sin tal fusión.

## La visita de un paso

El [prefijo forzado](PrefijoVecinas.lean) da n≡1989627 módulo 2²¹. Escribimos z=1+p−q, con c=y−3x para z=0 y c=3^(z−1)y−x para z≥1. Guardamos (z,c,x mod 81) y un intervalo entero que contiene 500x/n. En 21 se parte de (2,4,44) y [1140,1141]. La paridad izquierda a fija la derecha (a+c) mod 2 y el nuevo resto es 41(3ᵃx+a) mod 81. El [encierro](Encierro.lean) permite omitir intervalos incompatibles con una futura fusión. Si z=0, c impar y a=0, el nuevo sitio derecho supera el techo porque el nuevo izquierdo es al menos n.

El [cálculo](control_uno_prefijo.py) produce [190 filas](UnaDatos.lean). [Lean](UnaMarca.lean) comprueba que antes de llegar a la marca (0,2,59) se conserva el cierre con c>0. Por ello la marca es obligada. Sólo se entra desde (1,1,37) con a=0 y 500x≤532n al llegar. La primera fecha i de la marca cumple i≥29. Como y=3x+2, el suelo fuerza dos entradas impares consecutivas a la izquierda, también impares a la derecha. La relación persiste. Ahora el techo fuerza una división derecha y por paridad también izquierda. Queda y′=3x′+1. El suelo obliga a la siguiente entrada impar izquierda y la derecha es par. Los sitios se igualan por primera vez desde la marca en el cuarto paso.

Para usar sólo las i cifras bajas hace falta controlar X=Tⁱr. Para j≤i los dos orígenes r y n tienen las mismas paridades hasta j. Por inducción,

    3n Tʲr ≤ (3r+j) Tʲn.

En una mitad se mantiene la razón y en una entrada impar se añade a lo sumo 1/(3n) gracias al suelo. Si i≥r, en las r−37 fechas j≥21 con j+16<r se tendría Tʲr≤12r. No se puede repetir la pareja de fila y Tʲr. Una repetición daría la misma sucesión de paridades y estados hasta alcanzar la marca en una fecha anterior.

Las [ventanas de 16 entradas](UnaVentana.lean) admisibles junto con su fila dan 342929 posibilidades. La fila fija Tʲr módulo 81 porque desde 21 el peso ya es al menos 14. Las paridades fijan sus 16 cifras bajas. Así, por cada código caben a lo sumo ⌊12r/5308416⌋+1 valores, pues 5308416=81·2¹⁶. Para r≥1989627,

    342929 (⌊12r/5308416⌋+1) < r−37.

Esta [contradicción](UnaLongitud.lean) prueba i<r. Ahora 1500X<2128r y X=81s+59. Sirven m=54s+39 y b=2·3^(pᵢ−1). En efecto T(m)=X, y 3^pᵢ r≤2ⁱX permite acotar también b. [UnaVisita](UnaVisita.lean) prueba 1125m<1064r y 1125b<1064·2ⁱ. En particular, el visitante queda por debajo de 1064/1125 del origen en todos los levantamientos.

## La visita de cuatro pasos

Se parte de la [marca anterior](VISITA_CUATRO.md) con y=3x+11, q=p+1, x≡20 módulo 27 y 500x≤761n. En ella ya se conocen i≥28, 5i<r, m=(16X−23)/27 y b=16·3^(pᵢ−3). Falta saber cuántas fechas restan.

Desde (0,11) con intervalo [500,761] se propagan ambos bits y se toma la envolvente por estado de lo alcanzado en **a lo sumo** k pasos. El [generador](control_cuarenta_uno.py) conserva sólo los cambios. Las [330 filas](DemoraDatos.lean) para k≤40 tienen c>0. [DemoraCuatro](DemoraCuatro.lean) verifica que para k<40 cada salida viable queda en una fila de etiqueta a lo sumo k+1. Si faltan h pasos hasta la fusión, la inducción en h da k+h≥41. En la fila inicial k=0. El nivel 41 admite (1,0) en la envolvente, y el testigo siguiente demuestra que se puede alcanzar realmente.

## Por qué no se puede adelantar una fecha más

| H | n | Primera fecha necesaria | Exclusión física que verifica Lean antes de esa fecha |
|---:|---:|---:|---|
| 145 | 92006672007496341095360177033268757444582395 | 141 | [j≤3](UnaOptima.lean) |
| 107 | 365138383717900571848337056793066691032163395722455104258073058299 | 66 | [j≤max(12,i)](DemoraOptima.lean) |

Ambos tienen visita física de un paso en la fecha indicada. Los dos controles comprueban el marco completo, la primera igualdad y los pesos. La inversión exacta desde u da 2u y, sólo si u≡2 módulo tres, (2u−1)/3. En el segundo caso, para ahorrar ramas se usa que un múltiplo de 3 sólo puede duplicarse. También se excluye cualquier u superior al máximo alcanzable desde un menor, acotado iterando v↦⌊(3v+1)/2⌋ desde n−1. Si la inversión vuelve al sitio anterior se aplica la inducción en i. En particular, ningún j≤i puede adelantar el segundo ejemplo, por grande que sea J.

## Contraste de Fase 3

El [censo](control_plazos_fusion.py) conserva el peso uniforme **dentro de cada H**. Agrupa las clases módulo 2ᴴ hasta la primera visita de un paso en i. Cada prefijo aporta tantas clases como continuaciones hasta la primera fusión H. Comparar H distintos como densidades exigiría otra ley. Los [39258 prefijos](plazos_20261214.jsonl) son disjuntos para cada H y se guardan en `fase3ramas`. Los únicos H con clases hasta 164 son los de la tabla. Cada entrada de las dos columnas centrales es el **menor plazo de cobertura total** en esa población.

| H | Clases | J=1…3 | J=4…12 | Clases que esperan a H−4 con J=1 |
|---:|---:|---:|---:|---:|
| 80 | 6 | 28 | 28 | 0 |
| 88 | 46 | 28 | 28 | 0 |
| 107 | 6077 | 66 | 66 | 0 |
| 126 | 481280 | 103 | 85 | 0 |
| 145 | 38066522 | 141 | 93 | 204 |
| 164 | 3002966497 | 160 | 112 | 6018 |

A y B miden la fórmula en los dos cortes. C y D miden la unión con la regla adicional. En las filas de presupuestos `1/4` compara la fórmula con J=1 frente a permitir J=4. Las filas «marca» y «demora» usan como fórmula sólo la garantía en H−4 o H−41 y añaden la búsqueda efectiva con J=1 o J=4 respectivamente. La garantía se activa al llegar a su plazo aunque haya visitas anteriores. Cada fila cuenta clases salvo la última, que cuenta **ocho enteros fijos**. Se muestran cortes seleccionados de [fase3abcd](VARIACIONES.md).

| Reglas | H | Inicial | Final | A | B | C | D | Quedan al inicio | Quedan al final |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/4 | 107 | 26 | 65 | 0 | 6064 | 0 | 6064 | 6077 | 13 |
| 1/4 | 107 | 26 | 66 | 0 | 6077 | 0 | 6077 | 6077 | 0 |
| 1/4 | 126 | 26 | 85 | 0 | 481229 | 0 | 481280 | 481280 | 0 |
| 1/4 | 126 | 26 | 103 | 0 | 481280 | 0 | 481280 | 481280 | 0 |
| 1/4 | 145 | 26 | 92 | 0 | 38061392 | 0 | 38065982 | 38066522 | 540 |
| 1/4 | 145 | 26 | 93 | 0 | 38062238 | 0 | 38066522 | 38066522 | 0 |
| 1/4 | 145 | 26 | 140 | 0 | 38066318 | 0 | 38066522 | 38066522 | 0 |
| 1/4 | 145 | 26 | 141 | 0 | 38066522 | 0 | 38066522 | 38066522 | 0 |
| 1/4 | 164 | 26 | 85 | 0 | 3002525761 | 0 | 3002907547 | 3002966497 | 58950 |
| 1/4 | 164 | 26 | 111 | 0 | 3002856292 | 0 | 3002963341 | 3002966497 | 3156 |
| 1/4 | 164 | 26 | 112 | 0 | 3002881684 | 0 | 3002966497 | 3002966497 | 0 |
| 1/4 | 164 | 26 | 159 | 0 | 3002960479 | 0 | 3002966497 | 3002966497 | 0 |
| 1/4 | 164 | 26 | 160 | 0 | 3002966497 | 0 | 3002966497 | 3002966497 | 0 |
| 1/3 | 164 | 26 | 112 | 0 | 3002881684 | 0 | 3002881684 | 3002966497 | 84813 |
| 4/5 | 164 | 26 | 66 | 0 | 3002439177 | 40894671 | 3002705985 | 2962071826 | 260512 |
| 4/5 | 164 | 26 | 111 | 0 | 3002963341 | 40894671 | 3002965297 | 2962071826 | 1200 |
| 5/12 | 164 | 26 | 66 | 40894671 | 3002705985 | 40894671 | 3002705985 | 2962071826 | 260512 |
| 5/12 | 164 | 26 | 111 | 40894671 | 3002965297 | 40894671 | 3002965297 | 2962071826 | 1200 |
| Marca | 164 | 26 | 159 | 0 | 0 | 0 | 3002960479 | 3002966497 | 6018 |
| Marca | 164 | 26 | 160 | 0 | 3002966497 | 0 | 3002966497 | 3002966497 | 0 |
| Demora | 164 | 26 | 122 | 0 | 0 | 0 | 3002966497 | 3002966497 | 0 |
| Demora | 164 | 26 | 123 | 0 | 3002966497 | 0 | 3002966497 | 3002966497 | 0 |
| Física 1/65 | 107 | 65 | 66 | 0 | 8 | 0 | 8 | 8 | 0 |

En H=164 y corte 112 añadir cuatro pasos como presupuesto máximo resuelve las 84813 preguntas abiertas con un paso. Ya en 111, pasar de cuatro a cinco baja la cuenta de 3156 a 1200. Del quinto al duodécimo no cambia ninguna primera fecha de este censo. La coincidencia del plazo final admite adelantos individuales. En [primeras visitas](PRIMERAS_VISITAS.md) se demuestra la igualdad física de cinco a quince pasos con j≤i y se mide el efecto de quitar esa restricción.

**Control físico.** La [consulta](control_optimo_fusion.py) cruza `fase3clases` de `abc_afines` con los ocho prefijos de H=107 con `doce=66` en `fase3prefijos`. De cada resto R módulo 2¹⁰⁷ toma el menor n positivo en la clase divisible por 3⁷⁰. En los [ocho testigos](optimo_20261214.jsonl) se descarta todo j≤65 en i<66, aun con j>i. Sólo para estos enteros se contrasta la extensión física. Así queda probado también el margen físico óptimo de 41 para 4≤J≤65, con el tramo 13…65 apoyado en cálculo entero.

Se hicieron [dos inversiones](evidencia_optimo_fusion.txt). En la primera, si restan k inversiones desde u y 2ᵏ(u+1)≥3ᵏ(n+1), no puede haber un menor por 2(T(v)+1)≤3(v+1). En la segunda se salta sobre d−1 duplicaciones seguidas de una inversión impar, llegando a (2ᵈu−1)/3. Se recorre cada d admisible mientras no se supere el tope correspondiente. Se incluyen las vueltas al sitio anterior. Una cola de duplicaciones no puede producir el primer menor.

## Reproducción y alcance

El [control del censo](control_plazos_fusion.py) continúa el [cálculo por estados](control_cinco_fase3.py). Se verifica el suelo por pendientes y el techo por máximos separados de los numeradores, como en [el control hasta 126](CINCO_PASOS.md#controles-y-límites). Al primer éxito de un paso se deja de dividir ese prefijo y se cuentan las continuaciones por estado. En cada prefijo se calculan los mínimos con inversas y por separado con clases módulo 2ʲ. Se contrastan los totales con [otro conteo](control_picos.py) y las fechas hasta 126 con los lotes previos de SQLite. Las fechas intermedias entre presupuestos iguales se deducen por inclusión. [Salida completa](evidencia_plazos_fusion.txt) · [Marca](evidencia_uno_prefijo.txt) · [Demora](evidencia_cuarenta_uno.txt).

Desde esta carpeta, con la base generada, se pueden consultar los cruces y reproducir los controles en archivos temporales.

```bash
python3 -B consultar.py --abcd --serie abc_plazos_cuatro --indice 164
python3 -B verificar_variaciones.py --solo-base
python3 -B control_uno_prefijo.py --salida /tmp/UnaDatos.lean
python3 -B control_cuarenta_uno.py --salida /tmp/DemoraDatos.lean
python3 -B control_plazos_fusion.py --base ../../afirmaciones.db --hasta 164 --salida /tmp/plazos.jsonl
python3 -B control_optimo_fusion.py --base ../../afirmaciones.db --pasos 65 --salida /tmp/optimo.jsonl
```

Con las dependencias de [PrefijoVisita](PrefijoVisita.lean) compiladas en LEAN_PATH, el orden de los módulos nuevos es UnaDatos, UnaMarca, UnaVentana, UnaLongitud, UnaVisita, UnaOptima, DemoraDatos, DemoraCuatro, DemoraOptima y PlazosFusion. Lean 4.32.2 comprueba el enunciado conjunto. Los `#print axioms` sólo requieren, a lo sumo, propext, Classical.choice y Quot.sound. Las frecuencias y la comparación física de ocho representantes se verificaron con Python y enteros.
