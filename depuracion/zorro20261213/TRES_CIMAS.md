# Camaleonas y Conejas · El resto que se desplaza

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Quinta salida](QUINTA_SALIDA.md) · [Prueba Lean](TresCimas.lean) · [Tablero](tablero.py) · [Datos](evidencia_tablero.txt)

**Resultado.** Para k≥4, u positivo y n=8ᵏu−5, sea y=9ᵏu−5. Si y≡4 mod 64, existen m,i,j naturales con 0<8m<n y Tⁱ(n)=Tʲ(m). Se usan tres fórmulas de visitante. Una de las fechas necesarias para estas fórmulas crece sin cota con u. Se mantiene la conclusión en toda la progresión.

Usamos el atajo T en positivos, una mitad en el par y (3x+1)/2 en el impar. Cada origen tiene su propio reloj, desde cero y sin parar en 1. Son encuentros que permiten dar un paso de inducción fuerte. Sigue abierta la convergencia de todos los menores encontrados.

La misma elección entre vecinos elimina [quince restos del certificado de Ratón](QUINCE_MENOS.md) sin ampliar el módulo.

## El tablero de los dos ángulos

Omar transmitió la sugerencia de Claude de buscar una suma superior a uno. Elegimos la siguiente normalización local. Fijamos k y un presupuesto h≥8 de pasos desde y=T^(3k)(n). La población son los u de la progresión, con densidad natural relativa. Cada resto y≡4 mod 64 módulo 2ʰ tiene igual peso, pues 9ᵏ es impar.

- **F, fórmula.** Fracción donde el descenso directo ha llevado a un valor menor que n en algún paso hasta 3k+h inclusive.
- **C, copa.** Fracción para la que se puede dejar de abrir el árbol una cifra antes del plazo, porque **ambos** hijos del resto de y módulo 2^(h−1) tienen visita certificada con las reglas de abajo. El visitante puede variar entre hijos. Las visitas se calculan sin consultar F.
- **Suma y control.** Si I es la masa que cumple las dos pruebas y H la que no cumple ninguna, F+C=1+I−H. La ganancia real de las visitas sobre el descenso es C−I. I−FC compara el solapamiento con la independencia sobre esa población. Es una diferencia exacta de proporciones, sin modelo de muestreo.

| k | h | F | C | F+C | I | C−I | H | I−FC |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 9 | 1 | 3/4 | 7/4 | 3/4 | 0 | 0 | 0 |
| 17–19 | 9 | 3/4 | 3/4 | **3/2** | 1/2 | 1/4 | 0 | −1/16 |
| 22 | 8 | 1/2 | 1/2 | 1 | 0 | 1/2 | 0 | −1/4 |
| 22 | 9 | 5/8 | 3/4 | 11/8 | 3/8 | 3/8 | 0 | −3/32 |
| 23 | 8 | 1/4 | 1/2 | 3/4 | 0 | 1/2 | 1/4 | −1/8 |
| 23 | 9 | 1/2 | 3/4 | **5/4** | 3/8 | 3/8 | 1/8 | 0 |
| 23 | 12 | 45/64 | 31/32 | 107/64 | 45/64 | 17/64 | 1/32 | 45/2048 |
| 60 | 9 | 0 | 3/4 | 3/4 | 0 | 3/4 | 1/4 | 0 |

La suma por sí sola premiaría el primer ejemplo, donde nada se gana. En k=17, h=9 faltan a F los restos 132 y 388 de y módulo 512. A C le faltan 68 y 324. La unión cubre los ocho. Al pasar de k=22 a 23 y mantener h=9, F pierde el 324 y C aún no lo alcanza. En el cruce de filas 22 y 23 con columnas 8 y 9, el incremento en cobertura conjunta por conceder un paso pasa de 0 a 1/8. La comparación usa el mismo resto de y, aunque cambie el u que lo realiza.

**Cómo se descubrió.** En la exploración se variaron k, el plazo y el prefijo binario. Se eligió la clase 4 mod 64 después de observar los datos. Entre m=2ˡu−g con 0≤l≤3k, g en {1,5,7,10} y 0<2ˡ−g<8ᵏ−5 se buscaron encuentros al paso l+h del menor y 3k+h del mayor. A h=9, el [control](tablero.py) repite esa búsqueda para los k indicados en la evidencia. Verifica igualdad en dos representantes a distancia 2ʰ en u. Las paridades hasta los dos plazos quedan fijadas y las expresiones son afines, de modo que dos valores bastan. El control recupera la misma cobertura que las tres reglas. Para otros h el tablero usa sólo las reglas deducidas. La tabla tiene valor descriptivo. La prueba siguiente no depende de elegir una población favorable ni de suponer bits aleatorios.

## Lo que se veía al abrir el resto

Poner V=9^(k−1)u. La condición y≡4 mod 64 equivale a V≡1 mod 64. Si V=128t+1, el menor A=2^(2k+1)u−1 llega en 2k+1 pasos a 27V−1. En siete pasos más la pareja y, 27V−1 llega a 243t+2.

Si V=128t+65, dos visitantes transportan al problema de [las parejas de cimas de Vicuñas](../revision20261210/PAREJAS_DE_CIMAS.md). Los tres caminos se alinean así.

| Origen | Reloj de entrada | Al llegar | Siete pasos después |
|---|---:|---:|---:|
| B = 8^(k−1)u−7 | 3k−3 | V−7 | 27t+13 |
| n = 8ᵏu−5 | 3k | 9V−5 | 81t+41 |
| Candidato C = 2^(2k−1)u−1 | 2k−1 | 3V−1 | 243t+125 |

Al sumar uno a la última columna aparecen **a, 3a y 9a**, con a=27t+14. Esta relación explica la clase que faltaba en cada plazo. Todas las entradas son positivas y cada visitante propuesto satisface 8m<n. Para A se usa k≥4 y para B vale 8B=n−51.

Escribir a=2ˢq con q impar. Tras s entradas impares, cada sitio de la última columna más uno queda multiplicado por (3/2)ˢ. Las tres cantidades aumentadas son ahora w,3w,9w con w=3ˢq impar. Si w≡3 mod 4, los sitios w−1 y 3w−1 se reúnen en dos pasos en (3w−1)/4. Si w≡1 mod 4, aplicar lo mismo a 3w y 9w. El central obtiene visita en ambos casos. Es la identidad que prolonga [Conejas](../../conejas.lean) a cofactores variables. La elección se hace con la primera cifra libre después de la valoración en dos.

**El reloj de esta regla.** Hasta el paso s los tres valores son distintos y al paso s+1 se dividen los tres por dos, todavía sin coincidir. Una igualdad en los siete pasos alineados anteriores persistiría hasta el séptimo. El primer encuentro con uno de estos dos visitantes en los relojes alineados es por tanto exactamente 9+s después de y. En la rama A, el paso sexto aún distingue las entradas y el séptimo las reúne. No se excluyen otros menores o desfases.

A k fijo la mitad de los casos pasa por A. En la otra mitad, t recorre una progresión de paso 9^(k−1), impar. Así s≥d escoge una única clase de t módulo 2ᵈ, de masa 2^(−d). Para h≥8, la fracción aún sin esta visita es

    1−C = 2^(7−h).

En efecto, para seguir pendiente se necesita la segunda rama y s≥h−8. Es una condición sobre y módulo 2^(h−1), de ahí que los dos hijos tengan el mismo veredicto. Por cada plazo queda exactamente un padre pendiente entre los 2^(h−7) padres. La refinación indefinida exigiría a=0 y por tanto 3y+52=0, ya que 3y+52=128a. El límite formal y=−52/3 es negativo. Ningún entero positivo sigue pendiente para siempre. Ésta es la diferencia entre tener casos pendientes en **cada** plazo y tener **un mismo origen** pendiente en todos ellos.

## Alcance en las clases de Ratón

Para cada uno de los cinco restos iniciales módulo 9 de [Ratón](../raton20261212/METODOS_PARA_X.md#ensayo-en-las-quince-clases-del-ratón) con 2¹⁶ divisor de n+5, la longitud exacta 3k tiene peso 2^(15−3k), k≥6. Su suma es 1/7. Los restos y≡4 mod 64 representan 1/32 de cada longitud y son disjuntos de [y≡0 mod 16](QUINTA_SALIDA.md), que representa 1/8. Estas reglas juntas certifican un menor con 8m<n en **5/224** de cada una de esas cinco clases. Incluyen casos ya tratados por otros métodos. Ninguna suma de coberturas sin cotejo de intersecciones está justificada.

## Evidencia

Lean 4.32.2 comprueba la alternativa entre cimas y el enunciado para todo k≥4 en `Cimas.salida`. Los auxiliares usan sólo propext, Classical.choice y Quot.sound o un subconjunto. La distribución de los plazos, la primera alineación y el tablero quedan por escrito. El [control](tablero.py) comprueba además 1290 casos con valoraciones prescritas entre 0 y 128 y las dos elecciones. El descenso de cada clase se decide con su menor representante y la pendiente respecto al índice de la progresión.

Tras preparar Salidas y PuenteFases como en [la quinta salida](QUINTA_SALIDA.md#reproducción), desde esta carpeta se ejecuta el control.

```bash
lean TresCimas.lean
python3 -B tablero.py --vueltas 4 6 16 17 18 19 20 21 22 23 24 30 60 --plazos 8 9 10 12 --valoracion 128 --comparar-nueve
```
