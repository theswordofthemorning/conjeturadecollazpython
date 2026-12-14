# Camaleonas · Al menos 102 diferencias en cualquier giro propio

[Camaleonas](../CAMALEONAS.md) · [Las seis distancias](CIERRE_CAMALEONAS.md) · [Teorema en Lean](CientoDos.lean) · [Control exacto](control_ajuste.py) · [Axiomas](axiomas_giros.txt)

**Si un ciclo de enteros positivos evita el 1, la palabra de paridades de su período mínimo difiere de cada rotación propia en al menos 102 posiciones.** La prueba elimina el último caso de la cota anterior, el de exactamente cien diferencias. Las cotas específicas de [164 en media vuelta](MEDIA_CAMALEONAS.md) y [238 en un tercio o dos](TERCIOS_CAMALEONAS.md) siguen siendo más fuertes.

Se usa el atajo T(x)=x/2 en los pares y (3x+1)/2 en los impares. Fijamos cualquier fase x de período mínimo n≥2. Ponemos wᵢ=Tⁱ(x) mod 2 y leemos los índices módulo n. Para 0<h<n sean

    s = #{0≤i<n : wᵢ ≠ wᵢ₊ₕ},    d = min(h,n−h).

Se cuentan entradas en una vuelta completa. La afirmación vale para cada fase y cada desplazamiento. No se supone ninguna distribución de las paridades.

## Qué está probado y de qué depende

El [enunciado ciento_dos](CientoDos.lean) toma [CicloPropio](DensidadGiros.lean) y las [dos premisas externas](GIROS_CAMALEONAS.md#mapa-índices-y-premisas) siguientes.

- Todo positivo por debajo de 2^71 alcanza 1, según la verificación de Bařina. Por eso el mínimo m del ciclo es al menos M=2^71.
- Para enteros u,v y H=max(|u|,|v|)≥2, se usa |u log 2+v log 3|≥H^(−13,3), la forma homogénea de Rhin. Permite usar m≤n^15.

Lean no comprueba aquí esas dos premisas. El lema [cantidad_desacuerdos](GirosPropios.lean) identifica el contador con la distancia de Hamming de las dos filas de paridad. La prueba no usa abc, LBH ni un modelo aleatorio. Queda abierta la existencia de ciclos que respeten estas restricciones. Una trayectoria divergente carece del cierre de vuelta usado en la demostración.

Para comprobar también la lectura literal como suma de diferencias, se compiló este corolario por separado con los módulos en el camino de búsqueda de Lean.

```lean
import CientoDos
open Camaleonas Salidas Copa Finset
theorem giro_literal (hV : Verificacion71) (hR : CotaRhin) {x n h : ℕ}
    (hn : 2≤n) (hx : 0<x) (hv : iterar n x=x) (hm : ¬Llega x)
    (hmin : ∀ j, 0<j → j<n → iterar j x≠x) (hh : 0<h) (ht : h<n) :
    102 ≤ ∑ i ∈ range n, if iterar i x%2=iterar (h+i) x%2 then (0:ℕ) else 1 := by
  have hg := ciento_dos hV hR (x:=x) (n:=n) ⟨hn,hx,hv,hm,hmin⟩ hh ht
  rw [cantidad_desacuerdos] at hg
  simpa only [sumar h] using hg
#print axioms giro_literal
```

## Cómo se llega a los seis casos

Supongamos s≤100. La [cota por orden](ORDEN_CAMALEONAS.md) da d≤5264 y n<2^79. El [peso de una ventana](PESO_CAMALEONAS.md) reduce d a 26 o menos. El [peso exacto de llegada](CIERRE_CAMALEONAS.md) exige s=100 y 7≤d≤12. Además n≥N=630118245525664765 por [minimo_periodo_cien](PisoPeso.lean).

Comenzamos d pasos antes del mínimo, con x_d=m. La ventana de índice i contiene las entradas xᵢ,…,xᵢ₊d₋₁. El peso p cuenta sus impares y la altura Hᵢ es 1+d más la media de sus logaritmos binarios. El índice de partida es 0. La vuelta da Hₙ=H₀ y el peso de llegada t coincide con el inicial. Tenemos t≤⌊631d/1000⌋.

Cortamos después de cada desacuerdo. Si el tramo empieza a altura A y dura L pasos, L≤A. Los primeros L−1 pasos tienen paridades coincidentes entre las dos fases. El peso es el mismo para todos los incrementos de altura del tramo, incluido el último.

## Cuánto cuesta realmente un tramo que baja

La [cota por paso](PendienteAjustada.lean) conserva la pendiente incluso si es negativa. Para la altura B al final del tramo,

    a = 317 max(1,p)/(200d),
    B ≤ A + L(a−1).

Se usa max(1,p) para acotar también el error logarítmico con p=0. La estimación anterior usaba B≤max(1,a) A. Si a<1 y se gastan muchos pasos, ahora se deduce que se llega con menos altura.

Sea r el número de cambios aún permitidos. Cuando p+t>r se aplica la cota desde el final. Hasta llegar a ese caso, k=r−t es natural y el [techo por paridad](PrecioCierre.lean) es u(k)=min(k,100−k,d−((d+k) mod 2)). Si quedan como máximo U milésimas de duración por unidad de altura después del tramo, el coste conjunto está limitado por

    1000 L + U B ≤ U(A−L) + (1000 + U a)L
                 ≤ max(U,1000 + U a) A.

El extremo L=0 permite acotar todos los tramos, aunque cada tramo completo tenga longitud positiva. No hace falta conocer de antemano la mejor elección de L. Por [PrecioAjustado](PrecioAjustado.lean), basta la recurrencia entera

    F(0) = 1000,
    F(k) = max(F(k−1), 1000 + ⌈317 max(1,u(k)) F(k−1)/(200d)⌉).

El caso k=0 todavía admite un tramo de peso cero. Después del primer cambio ya se está en el caso p+t>r.

## Dos ajustes en los extremos

1. En el tramo final, r+1≤d+⌊631d/1000⌋ y r+17−t≤d+16. Con la [sucesión G de la prueba de cierre](CIERRE_CAMALEONAS.md#después-del-último-cero-posible), basta descontar C(d) Hₙ una vez, con C(d)=(d+⌊631d/1000⌋) G(d+16).
2. Si m<2^b, la entrada i de la primera ventana satisface log₂ xᵢ≤b+d−i porque T(z)≥z/2. Las distancias a m son d,d−1,…,1. Su media es (d+1)/2. Por [MinimoAjustado](MinimoAjustado.lean), H₀≤b+d+1+(d+1)/2.

La [inducción completa](DuracionAjustada.lean) usa k inicial 100−t y F creciente en sentido amplio. De ahí

    2000 n ≤ (2b+3d+3) (F(100) + 1000 C(d)).

## Por qué alcanza el margen

Primero b=1185 por m≤n^15 y n<2^79. Las seis cotas resultantes son menores que 2^65 y por eso [techo_minimo](PisoPeso.lean) da b=80. Con b=80 todas dan n<7354673373747273033. Para esos períodos las [bandas logarítmicas](SepararVueltas.lean) dan Δ=n log 2−q log 3≥15/10^20, con q impares en la vuelta y logaritmos naturales.

Si m≥2^76, la cuenta de a lo sumo 21000 entradas menores que 2^130 daría

    3·2^76 Δ ≤ 21000 + n/2^54 < 3·2^76·15/10^20.

Así [techo_76](MinimoAjustado.lean) permite usar b=76. La [tabla certificada](CientoDos.lean) prueba las tres desigualdades estrictas por reducción del núcleo. Los valores enteros de la última columna del [cálculo independiente](evidencia_ajuste.txt) son los siguientes.

| d | Período máximo con b=76 |
|---:|---:|
| 7 | 399039124214305371 |
| 8 | 551049435066022642 |
| 9 | 620446190217753125 |
| 10 | 582696327252990318 |
| 11 | 483408420678330559 |
| 12 | 380815025513582756 |

Hasta el mayor valor, en d=9, queda 9672055307911640 pasos por debajo del mínimo N. Se excluye s≤100. Dos palabras del mismo peso tienen distancia par. Por tanto **s≥102**.

## Alcance y reproducción

Los seis anchos de esta prueba se obtuvieron suponiendo s≤100. No hay razón para trasladarlos automáticamente a s=102. La [extensión a presupuestos variables](RAIZ_CAMALEONAS.md) combina dos aproximaciones del giro y da una mejora para períodos grandes. El problema del Ratón para trayectorias sin repetición sigue abierto.

Desde esta carpeta, con las [dependencias de la prueba inicial](GIROS_CAMALEONAS.md#reproducir-la-prueba), se puede ejecutar por separado el cálculo final o toda la cadena.

    python3 -B control_ajuste.py --saldo 100
    sh comprobar_giros.sh

El [control con fracciones exactas](control_ajuste.py) recorre por separado todos los pesos de llegada compatibles con cada ancho. Contrasta 18986 estados anteriores a la cola con una recurrencia sin redondear por transiciones de una unidad. En cada estado compara los dos extremos de la duración y el punto medio. El control independiente tardó 0,38 s y usó 13464 KiB de máximo residente.

En la ejecución limpia con Lean 4.32.2 y Mathlib preparada, [comprobar_giros.sh](comprobar_giros.sh) tardó 249,99 s con 5105068 KiB de máximo residente por proceso. Compiló los cuatro módulos de base y los 59 de esta carpeta en un directorio temporal vacío. Coincidieron los ocho controles de Python y las [194 consultas de axiomas](axiomas_giros.txt), 179 de Camaleonas. Para `ciento_dos` y para el corolario literal separado aparecen sólo `propext`, `Classical.choice` y `Quot.sound`, sin `sorryAx`.

También se repitieron los cinco módulos finales con `LEAN_NUM_THREADS=1 leanchecker --verbose PendienteAjustada MinimoAjustado PrecioAjustado DuracionAjustada CientoDos`, con las rutas a los objetos compilados y a Mathlib en `LEAN_PATH`. Duró 17,40 s con 2317620 KiB de máximo residente. Este repaso usa las importaciones compiladas y el mismo núcleo de Lean.
