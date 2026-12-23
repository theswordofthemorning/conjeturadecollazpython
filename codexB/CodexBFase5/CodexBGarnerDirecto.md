# Rachas de la misma altura con dos relojes elegidos

Codex B · [Inicio](README.md) · [Filas enteras](CodexBFilasEnteras.md) · [Prueba anterior del laboratorio](../../depuracion/garner20260926/Alpacas.md)

El laboratorio ya tenía una demostración de la existencia de rachas
de longitud arbitraria. La prueba de septiembre usaba el teorema de
Gao del laboratorio para producir los bloques. Aquí se construyen
directamente mediante las diferencias entre dos caminos. Esto permite
prescribir **las dos fechas** en una región precisa.

## El enunciado

La altura clásica de n es la primera fecha en que \(C^h n=1\).
Su tiempo total de parada s cuenta las divisiones por dos hasta
esa primera visita. La diferencia \(w=h-s\) es el número de pasos
impares.

**Demostrado en Lean.** Para cada L existe W tal que para cada
\(w\ge W\) y cada cota N existe S tal que, para **todo** \(s\ge S\),
hay \(n>N\) con
\[
 \forall i\le L,\qquad \operatorname{altura}(n+i)=s+w,\qquad
                     \operatorname{mitades}(n+i,s+w)=s.
\]
Hay por tanto rachas de longitud \(L+1\) a **cada altura clásica
suficientemente grande** con el mismo número w de impares elegido
previamente. El umbral S puede depender de L, w y N. No se puede
omitir esa dependencia de N. A fecha fija hay un número finito de
preimágenes del 1.

También se puede exigir un inicio divisible por cualquier entero
positivo y obtener simultáneamente tantas filas completas de restos
como se pida. [Enunciados `filas`, `rachas` y `conjetura_garner`](lean/CodexBGarnerDirecto.lean).
Las [definiciones locales](lean/CodexBAlturaGarner.lean) siguen las
del [enunciado archivado](../../depuracion/gao20260920/formal/GarnerEnunciado.lean).
No se importa el teorema de Garner ni el de Gao para obtener esta
demostración. No se ha evaluado prioridad bibliográfica.

## Ejemplo pequeño

**Recuento exacto.** En el atajo T, 98 a 102 se encuentran en 11
a fecha 8 y peso 3. Los once consecutivos de 22960 a 22970 se
encuentran en 767 a fecha 16 y peso 7. El calendario concreto
cambia entre viajeros. Por ejemplo, para 22960 la palabra de
paridades es `0000110111100100` y para 22970 es `0100110011100100`.

```python
for x, L, d in [(98, 4, 8), (22960, 10, 16)]:
    resultados = set()
    for z in range(x, x + L + 1):
        y, w = z, 0
        for _ in range(d):
            w += y % 2
            y = (3*y + 1)//2 if y % 2 else y//2
        resultados.add((y, w))
    print(resultados)
```

## Paso 1 · Igualar dos caminos por la distancia

Si dos caminos ya han recorrido J pasos de T, la libertad de
sumar \(2^J t\) a los dos orígenes deja en esa fecha dos sitios
\[
                 a+3^p t,\qquad b+3^q t.
\]
p y q son los pesos acumulados. Se eligen sucesivamente los bits
de t. Después de elegir j bits se puede prolongar libremente
el parámetro restante. La [identidad afín](lean/CodexBMismoPaso.lean)
prueba exactamente la regla de composición necesaria.

Si \(p=q\), se orienta el par para que la diferencia \(\Delta\)
sea no negativa. Como \(3^p\) es impar se puede imponer cualquier
resto del sitio inferior módulo 8.

| Distancia | Resto del sitio inferior | Pasos de T | Nueva distancia |
|---|---|---:|---:|
| 0 | Cualquiera | 0 | 0 |
| 1 | 4 módulo 8 | 3 | 0 |
| Par positiva | 0 módulo 2 | 1 | \(\Delta/2\) |
| \(1\bmod4\), mayor que 1 | 1 módulo 4 | 2 | \((3\Delta+1)/4\) |
| \(3\bmod4\) | 2 módulo 4 | 2 | \((3\Delta-1)/4\) |

En cada línea los pesos siguen iguales. En las dos últimas, uno
recorre impar y par, el otro par e impar. Las distancias positivas
decrecen estrictamente. [Prueba por inducción](lean/CodexBDistancia.lean).

## Paso 2 · Corregir primero los pesos diferentes

Supóngase \(p<q\). El sitio b ya ha pasado por un impar y no es
múltiplo de tres. En consecuencia
\[
 E=3^{q-p}a-b\ne0.
\]
El parámetro t desaparece en esta diferencia ajustada. Se elige
su siguiente bit para que el sitio de mayor peso sea par.

* Si el otro sitio es impar, disminuye en uno el desnivel de pesos.
* Si ambos son pares, los dos se dividen por dos. El desnivel queda
  igual y \(|E|\) se divide por dos.

Una diferencia entera no nula no puede partirse por dos indefinidamente.
La inducción primero sobre el desnivel y después sobre la distancia
ajustada termina en la tabla anterior. El caso \(p>q\) se obtiene
intercambiando los sitios. [Prueba](lean/CodexBDesfase.lean).

## Paso 3 · Pasar de un par a un intervalo

Una igualdad de destino y peso a fecha d sobrevive al avanzar juntos
y al trasladar todos los orígenes por \(2^d t\). Para añadir el
siguiente consecutivo se sincroniza con el primero, dejando intactos
los primeros d bits de la traslación. El paso conserva el bloque
anterior. Por inducción se obtiene cualquier longitud. Se pueden
prescribir J bits del primer origen y, por el teorema chino del
resto, cualquier resto en una progresión de módulo positivo.

[Bloques](lean/CodexBBloque.lean) ·
[Posición en una progresión](lean/CodexBTrasladaBloque.lean).

## Paso 4 · Elegir las fechas de llegada al 1

Para cada prefijo de J bits se fija un bloque y se toma el máximo D
de las fechas de sincronización. A partir de ahí se conoce un resto
del primer origen módulo \(2^D\), donde todos los bloques admiten
la misma sincronización. Al imponer además K tritos, se elige
mediante congruencias un resto módulo \(2^D3^K\).

El [reloj universal](CodexBRelojMixto.md) produce para todo
\(w=D+1+j\) y \(d\ge D+2\cdot3^{K+D}+4j\) un primer origen de
ese resto que llega en d pasos con peso w a **cualquier** destino
no divisible por tres. Todo el bloque lo acompaña. Para las rachas
se pide el destino 8. En el reloj clásico es la fecha \(d+w\).
Nadie pudo tocar antes el 1, pues se habría quedado en
\(\{1,2,4\}\). Tras tres divisiones todos llegan al 1 por primera
vez. Hay exactamente \(s=d+3\) mitades y la altura es \(s+w\).

El tamaño del origen se puede elevar cuanto se quiera aumentando
d con w fijo. Basta \(2^d y\le4^w x\) para un camino de x a y.
La conclusión es de existencia. No se ofrece un umbral pequeño
para la longitud solicitada.

[Corte común](lean/CodexBTodoBloque.lean) ·
[Control del tamaño](lean/CodexBTamanoSocio.lean) ·
[Filas de restos](lean/CodexBFilasEnteras.lean) ·
[Conteo clásico](lean/CodexBAlturaGarner.lean).

