# Gatas y Ratón · Visita de un paso antes del retorno y antes de la fusión

14 de diciembre de 2026 · [Recorrido](RECORRIDO.md) · [La visita de cuatro pasos](MARGEN_VISITA.md) · [La cota del 16](ALTURA_VECINAS.md)

## Dos plazos distintos

Para n>1 entero, xᵢ=Tⁱ(n), yᵢ=Tⁱ(n+1), donde T divide por dos al par y envía al impar a (3x+1)/2, también después de alcanzar 1. Los pesos pᵢ y qᵢ cuentan entradas impares en [0,i). El primer retorno R es la primera fecha positiva con y=x+1 y p=q. En una fusión equilibrada H se tiene x=y y p=q. Se exige xᵢ≥n hasta el plazo considerado inclusive. M es el máximo de los dos recorridos hasta ese mismo plazo. Una visita en i significa Tʲ(m)=xᵢ para algún entero 0<m<n y 0≤j≤J. No hay ley aleatoria.

**Ínfimos exactos de M/n en ausencia de visitas**

| Fechas revisadas | Plazo del suelo y el máximo | 1≤J≤3 | 4≤J≤64 |
|---|---|---:|---:|
| 0≤i<R | R | 2048/243 | 256/27 |
| 0≤i<R | Primera fusión H posterior a R | 2048/243 | 256/27 |
| 0≤i<H | Primera fusión H | 12 | 12 |
| 0≤i≤H | Primera fusión H | 12 | 12 |

Ninguno se alcanza. Las cotas inferiores se deducen de teoremas de Lean. Las construcciones de aproximación usan rotaciones y comprobaciones finitas sobre enteros. Las dos primeras filas para J≥4 están en [El techo exacto de la visita de cuatro pasos](MARGEN_VISITA.md). En las demás celdas basta una sola aplicación de T al visitante para forzar la cota. En particular, una primera fusión con M<12n+8 y sin descenso izquierdo descarta a n como menor contraejemplo a Collatz. Se desconoce si se alcanza una fusión con esas propiedades en general.

## Antes del primer retorno

Si **243M<2048n+2878** hasta R, la [visita de cuatro pasos](VisitaMargen.lean) es aplicable, pues 27M<256n+462. En su fecha i, con 0<i<R, se tiene xᵢ=27t+20. El origen de cuatro pasos es d=16t+11. El origen de uno es m=18t+13, impar con 3m+1=2xᵢ. De 8m=9d+5 resulta

    2048m+2878 = 9(256d+462) ≤ 243M.

Así m<n y T(m)=xᵢ. Lo comprueba [Franjas.Margen.unPaso](UnoRetorno.lean). Basta un retorno cualquiera para el enunciado formal. Aplicándolo al primero se obtiene el orden de fechas indicado.

### Aproximación al límite 2048/243

Se usa el mismo comienzo de 16 pasos que en [la construcción de cuatro pasos](MARGEN_VISITA.md#aproximación-desde-arriba), con n≡0 módulo 27. Al fijar una palabra izquierda se fija el resto módulo dos elevado a su longitud. Siempre hay n arbitrariamente grandes con ambos restos. A palabra fija xᵢ/n e yᵢ/n tienden a 3^pᵢ/2ⁱ y 3^qᵢ/2ⁱ. Los bloques empiezan en y=3x+20 y x≡17 módulo 27 tras la entrada. Las palabras A y C devuelven esas condiciones.

| Bloque | Palabra izquierda | Factor de la pendiente izquierda |
|---|---|---:|
| Entrada | 1101101101011011 | 3¹¹/2¹⁶ |
| A | 0101101101101011011 | 3¹²/2¹⁹ |
| C | 010111011101101100101011011 | 3¹⁷/2²⁷ |
| Salida | 010111011100101101101101101110010110110110111100101101101101101101001101 | 3⁴⁵/2⁷² |

El [control](control_uno.py) invierte hasta tres pasos desde cada fecha anterior al retorno. Para la pendiente local izquierda S y una inversión con a pasos impares en j pasos, el cociente G/S con G=3ᵃ/2ʲ es el umbral de la pendiente de entrada que excluye ese origen. En efecto, si se entra con pendiente W, el origen dividido por n tiende a WS/G. Se incluye j=0 para imponer el suelo. Desde R y hasta H sólo se pide el suelo. Los [valores exactos](evidencia_uno.txt) dan lo siguiente.

- En la entrada ningún umbral supera uno y los empates dan orígenes ≥n por comparación de constantes. El máximo de pendientes es inferior a ocho.
- En A y C el máximo de G/S es 8/3. El máximo de las dos pendientes locales es 3, excluido el extremo final que se cuenta al entrar al siguiente bloque.
- En la salida el máximo de G/S es D=2048/729. Los únicos empates corresponden al mismo origen en las fechas locales 12, 13 y 14 con j=1, 2 y 3. Hay retorno en 67 y fusión en 72. El máximo de pendientes locales es 3 y se da sólo al comienzo.

Se conserva W en (8/3,D) eligiendo A cuando AW<D, y C en otro caso. Aquí A y C también denotan sus factores. Se tiene A/C=256/243=D/(8/3). En logaritmos la transformación es una rotación irracional de paso log A módulo log(256/243), por independencia de las potencias de dos y tres. Los bordes no ocurren por los exponentes. Por densidad se llega arbitrariamente cerca de D/A por arriba. Allí se elige excepcionalmente A y se añade la salida. Se entra con V=AW>D tan próximo a D como se quiera. Al tomar n suficientemente grande, no hay visitas antes de R y el máximo relativo hasta R o H tiende a 3V. Esto prueba el ínfimo de las dos primeras filas para 1≤J≤3.

Para llegar por debajo se eligen máximos sucesivos de W cada vez más próximos a D y se añade directamente la salida. Así el pico sigue en su comienzo. Sólo el origen de los tres empates pasa a ser menor que n. Las demás comparaciones de la salida tienen margen estricto por finitud, y los bloques anteriores se tratan a palabra fija. Si X es el izquierdo al comenzar la salida, los doce pasos iniciales dan 4096xᵢ=2187X+7994. Como M=3X+20 y 3m+1=2xᵢ, se alcanza **243M=2048m+2878**. Esto demuestra la optimalidad de la ordenada en la cota del visitante para esos tres presupuestos.

## Antes de la fusión

Si **M<12n+8** hasta una fusión equilibrada en H, hay un retorno i con 0<i<i+1<H, xᵢ par y xᵢ≥2n. Para el primero que cumple estas condiciones,

    xᵢ≡1 (mod 3),    4xᵢ+4≤M,
    m=(xᵢ−1)/3,    T(m)=xᵢ₊₁,    0<m<n,    12m+8≤M.

La afirmación no exige que H sea la primera fusión. El retorno señalado puede ser posterior al primero. La visita queda estrictamente antes de H.

### Cómo se fuerza el retorno par

[AlturaVecinas.Visita.primero](VisitaFusion.lean) da el retorno, xᵢ≡1 módulo 3 y 4xᵢ+4≤M ya bajo M<16n. En efecto, hasta el primer retorno par con x≥2n se conserva el [orden de la cota del 16](ALTURA_VECINAS.md#por-qué-aparece-16). En su prueba sólo se necesita x<2n al dividir por dos el izquierdo en un retorno. Los retornos con izquierdo impar pueden ser altos. Si nunca apareciera el par indicado, el orden estricto a pesos iguales impediría la fusión.

Para localizar al visitante se mantienen simultáneamente cinco implicaciones. En la fecha cero las garantiza M≥8n+4 por [AlturaVecinas.ocho](AlturaVecinas.lean).

| Condición | Consecuencia |
|---|---|
| p=q, y=x+1 | 4x+4≤M y además x<2n o x≡1 módulo 3 |
| p=q, y=x+2 | 2x+4≤M y además x<4n o x≡2 módulo 3 |
| p=q, y=x+4 | x<8n |
| p=q+1, x+1=3y | 2x+4≤M |
| p=q+1, x+2=3y | x+4≤M |

La prueba de `acotar` sustituye en cada fila las dos ecuaciones de T para cada una de las cuatro paridades, usando también que el lado con mayor peso es unidad módulo tres. Por ejemplo, para llegar a vecinos con igual peso por dos mitades se parte de la segunda fila. Si el nuevo izquierdo es ≥2n, la división transforma el resto dos en uno. La otra llegada posible parte de la cuarta fila con el izquierdo par y el derecho impar. Allí x≡2 módulo 3 antes de dividir. La llegada por impar izquierdo y par derecho exigiría y=3x+3 con q=p+1, imposible módulo tres.

En el retorno obtenido, xᵢ es par y xᵢ≡1 módulo 3, de modo que m es impar y positivo. Al paso siguiente los pesos difieren. Se tiene 12m+8=4xᵢ+4≤M. [AlturaVecinas.Visita.visita](VisitaFusion.lean) concluye m<n bajo M<12n+8.

[Igualdad en Lean](IgualdadFusion.lean). Para n=132200098899740482555 hay una primera fusión en H=70. El máximo es y₆₃=1568320254988682172380. El retorno en 65 da m=130693354582390181031. Es el único origen menor que llega en un paso a alguna fecha de 0 a 70, llega en 66 y cumple M=12m+8.

### Por qué se conserva el 12 hasta 64 pasos

Se retoman la entrada, los bloques A y B y la rotación en (8/3,3) de [la prueba para 64 pasos](MARGEN_VISITA.md#por-qué-el-mismo-límite-resiste-hasta-64-pasos). Se impone n≡0 módulo 3⁴³. Tras los bloques se añade directamente la palabra de 54 pasos

    011011011010101101101101101101101101101101101101001101

La pendiente objetivo al entrar es W₀=2⁴⁹/3³⁰, interior a (8/3,3). Podemos aproximarla desde cada lado. Suficientemente cerca, los cuatro bloques anteriores son A,A,B,A. Para comprobarlo se divide W₀ sucesivamente por A,B,A,A. Cada cociente queda en el intervalo abierto y reproduce la rama correspondiente de la rotación. Por continuidad vale en un entorno. Esos cuatro bloques contienen 46 impares y por tanto fijan el resto izquierdo módulo 3⁴³, con independencia de los bloques anteriores.

[El cálculo](control_fusion.py) toma ese resto y recorre la palabra hasta la fusión inclusive. A W₀ el mínimo izquierdo relativo es 34359738368/31381059609>1 y el único máximo común vale 12 a la derecha en la fecha local 47. El primer retorno cae en 49, con pendiente izquierda 3. Le sigue la posible visita en 50. La primera fusión tiene lugar en 54.

Para comprobar las inversas se agrupan k−1 duplicaciones y una inversión impar en el salto u↦(2ᵏu−1)/3. Si u es múltiplo de tres no hay salto. Si u≡2 se prueban los k impares y si u≡1 los pares positivos. Terminar con duplicaciones sólo reduce G. Se detiene una rama si ni siquiera tomando impares en todos los pasos restantes se alcanzaría la pendiente izquierda de la fecha. Bastan 43 cifras ternarias, pues 3⁴³>12·2⁶⁴. En los [1 946 631 nodos](evidencia_fusion.txt), G nunca supera la pendiente izquierda. Los únicos empates son las llegadas del mismo m de las fechas 50 a 54 con 1 a 5 pasos respectivamente. Para la entrada y los bloques interiores rige el control anterior de 64 pasos.

Por arriba de W₀ desaparecen todos los empates y quedan excluidos los orígenes menores, incluida la fecha H, al escoger n suficientemente grande a palabra fija. Así M/n se acerca a 12. Por debajo de W₀ y suficientemente cerca, sólo el origen de esos empates pasa a ser menor. En la fecha 47 el derecho vale exactamente cuatro veces el izquierdo de 49 más cuatro, por las paridades del tramo. Se obtiene M=12m+8. También aquí la ordenada es óptima para 1≤J≤64. No se afirma que M=12n+8 se alcance sin visita.

## Reproducción y límite

En Bash desde esta carpeta, con el mismo `LEAN_PATH` después de [compilar la cota de cuatro pasos](MARGEN_VISITA.md#verificación),

```bash
set -eo pipefail
for m in UnoRetorno VisitaFusion IgualdadFusion
do
    lean -R .. -o "$LEAN_PATH/$m.olean" "$m.lean"
done
python3 -B control_uno.py --vueltas 22 | diff -u evidencia_uno.txt -
python3 -B control_fusion.py --pasos 64 | diff -u evidencia_fusion.txt -
```

Lean 4.32.2 da sólo propext, Classical.choice y Quot.sound en las consultas `#print axioms` de estos resultados. Las aproximaciones y la exclusión de visitas de hasta 64 pasos en las familias son pruebas escritas con cálculo finito. Queda abierta la extensión a presupuestos arbitrarios.
