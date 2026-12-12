# Fase 2 «Ratón con Collatz» · 12-12-2026 · genera Contraofensiva.lean.
#
# Usa las armas de contraofensiva.py (bajada, visita y antepasado) y escribe cada
# clase conquistada como una regla que Lean comprueba con formas lineales a t + b.
# El .lean copia el contenido de IgualdadIdentitaria.lean (para comprobarse suelto)
# y le añade la maquinaria, el certificado y el teorema final.
#
# Uso: python -B -X utf8 certificado.py [PROFUNDIDAD]
# Después: lean Contraofensiva.lean

import os
import sys
import contraofensiva as c

PROFUNDIDAD = 16       # nivel final: módulo 36 * 2^(PROFUNDIDAD - 2)
MAX_DOBLES = 3
RAICES = [3, 7, 15, 19, 27, 31]    # rebeldes módulo 36
CARPETA = os.path.dirname(os.path.abspath(__file__))


def hasta_el_punto(M, r, j):
    # j preguntas del atajo desde la forma (M, r); devuelve la forma y los pasos clásicos.
    A = M
    B = r
    pasos = 0
    for i in range(j):
        if B % 2 == 0:
            A = A // 2
            B = B // 2
            pasos = pasos + 1
        else:
            A = 3 * A // 2
            B = (3 * B + 1) // 2
            pasos = pasos + 2
    return A, B, pasos


def aplicar_cadena(A, B, cadena):
    # Caminar hacia atrás: D es x -> 2x (un paso clásico de vuelta),
    # I es x -> (2x-1)/3 (dos pasos clásicos de vuelta).
    pasos = 0
    for letra in cadena:
        if letra == "D":
            A = 2 * A
            B = 2 * B
            pasos = pasos + 1
        else:
            assert A % 3 == 0 and B % 3 == 2
            A = 2 * A // 3
            B = (2 * B - 1) // 3
            pasos = pasos + 2
    return A, B, pasos


def paso(n):
    if n % 2 == 0:
        return n // 2
    return 3 * n + 1


def camino(k, n):
    for i in range(k):
        n = paso(n)
    return n


def arbol(M, r, a, cuenta):
    res = c.examinar(M, a, r)
    if res is not None and res[0] == 0:
        t0, j, arma, A, B = res
        _, _, pN = hasta_el_punto(M, r, j)
        if arma == "bajada":
            mA, mB, pM = A, B, 0
        else:
            mA, mB, pM = aplicar_cadena(A, B, arma)
        assert mA <= M and 1 <= mB < r
        for t in range(3):     # control numérico antes de pasárselo a Lean
            N = M * t + r
            m = mA * t + mB
            assert m < N and camino(pN, N) == camino(pM, m)
        cuenta["reglas"] = cuenta["reglas"] + 1
        clave = "bajada" if arma == "bajada" else ("antepasado" if j == 0 else "visita")
        cuenta[clave] = cuenta.get(clave, 0) + 1
        return ("regla", pN, pM, mA, mB)
    if a == PROFUNDIDAD:
        cuenta["abiertas"] = cuenta["abiertas"] + 1
        return ("abierta",)
    return ("partir", arbol(2 * M, r, a + 1, cuenta), arbol(2 * M, r + M, a + 1, cuenta))


def escribir(nodo, lineas, prefijo):
    # Una hoja por línea: los «(.partir» que se abren van delante de la primera hoja.
    if nodo[0] == "abierta":
        lineas.append("  " + prefijo + ".abierta")
    elif nodo[0] == "regla":
        lineas.append("  " + prefijo + "(.regla %d %d ⟨%d, %d⟩)" % nodo[1:])
    else:
        escribir(nodo[1], lineas, prefijo + "(.partir ")
        escribir(nodo[2], lineas, "")
        lineas[-1] = lineas[-1] + ")"


MAQUINARIA = r'''
/-! # Contraofensiva contra los rebeldes

Una regla conquista una clase entera `N = M t + r` (para todo `t`) con un gemelo
menor `m = α t + β`. Lean no la prueba número a número: camina con formas
lineales, que valen para todos los `t` a la vez. -/

/-- Una forma lineal: el número `a * t + b`, para todo `t`. -/
structure Forma where
  a : Nat
  b : Nat
deriving DecidableEq

def Forma.val (f : Forma) (t : Nat) : Nat := f.a * t + f.b

/-- Un paso del mapa clásico sobre una forma, si su paridad no depende de `t`. -/
def pasoF (f : Forma) : Option Forma :=
  if f.a % 2 = 0 then
    (if f.b % 2 = 0 then some ⟨f.a / 2, f.b / 2⟩ else some ⟨3 * f.a, 3 * f.b + 1⟩)
  else none

theorem pasoF_bien {f g : Forma} (h : pasoF f = some g) (t : Nat) :
    paso (f.val t) = g.val t := by
  obtain ⟨a, b⟩ := f
  simp only [pasoF] at h
  split at h
  · rename_i ha
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have e : 2 * k * t = 2 * (k * t) := Nat.mul_assoc 2 k t
    have k2 : 2 * k / 2 = k := by omega
    split at h
    · rename_i hb
      cases h
      simp only [Forma.val]
      rw [e, paso_par (by omega), k2]
      omega
    · rename_i hb
      cases h
      simp only [Forma.val]
      rw [e, paso_impar (by omega)]
      have e3 : 3 * (2 * k) * t = 3 * (2 * (k * t)) := by rw [Nat.mul_assoc, e]
      rw [e3]
      omega
  · cases h

/-- `k` pasos sobre una forma, mientras la paridad no dependa de `t`. -/
def caminoF : Nat → Forma → Option Forma
  | 0, f => some f
  | k + 1, f =>
    match caminoF k f with
    | some g => pasoF g
    | none => none

theorem caminoF_bien : ∀ (k : Nat) (f g : Forma), caminoF k f = some g →
    ∀ t, camino k (f.val t) = g.val t
  | 0, f, g, h, t => by
    simp only [caminoF] at h
    cases h
    rfl
  | k + 1, f, g, h, t => by
    simp only [caminoF] at h
    split at h
    · rename_i g' hg'
      show paso (camino k (f.val t)) = g.val t
      rw [caminoF_bien k f g' hg' t]
      exact pasoF_bien h t
    · cases h

/-- Una regla: la clase `M t + r` llega en `pN` pasos a la misma forma a la que
llega `m` en `pM` pasos, y `m` es menor que `M t + r` para todo `t`. -/
def reglaBien (M r pN pM : Nat) (m : Forma) : Bool :=
  match caminoF pN ⟨M, r⟩, caminoF pM m with
  | some g, some h => g == h && decide (m.a ≤ M) && decide (m.b < r) && decide (1 ≤ m.b)
  | _, _ => false

theorem reglaBien_bien {M r pN pM : Nat} {m : Forma} (h : reglaBien M r pN pM m = true)
    (t : Nat) : 1 ≤ m.val t ∧ m.val t < M * t + r ∧ Identicos (M * t + r) (m.val t) := by
  unfold reglaBien at h
  split at h
  · rename_i g g' hg hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hgg, ha⟩, hb⟩, h1⟩ := h
    subst hgg
    refine ⟨?_, ?_, ?_⟩
    · simp only [Forma.val]
      omega
    · simp only [Forma.val]
      have := Nat.mul_le_mul_right t ha
      omega
    · refine ⟨pN, pM, ?_⟩
      have h1 := caminoF_bien pN ⟨M, r⟩ g hg t
      have h2 := caminoF_bien pM m g hg' t
      simp only [Forma.val] at h1 h2 ⊢
      rw [h1, h2]
  · cases h

/-- El árbol de la campaña: cada clase queda abierta, conquistada por una regla,
o partida en sus dos mitades (el módulo se duplica). -/
inductive Arbol where
  | abierta : Arbol
  | regla : Nat → Nat → Forma → Arbol
  | partir : Arbol → Arbol → Arbol

def cubre : Nat → Nat → Arbol → Bool
  | _, _, .abierta => true
  | M, r, .regla pN pM m => reglaBien M r pN pM m
  | M, r, .partir i d => cubre (2 * M) r i && cubre (2 * M) (r + M) d

def abiertas : Nat → Nat → Arbol → List (Nat × Nat)
  | M, r, .abierta => [(M, r)]
  | _, _, .regla _ _ _ => []
  | M, r, .partir i d => abiertas (2 * M) r i ++ abiertas (2 * M) (r + M) d

/-- Si el árbol está bien, cada `M t + r` cae en una clase abierta o tiene gemelo menor. -/
theorem cubre_bien : ∀ (A : Arbol) (M r : Nat), cubre M r A = true → ∀ t,
    (∃ p ∈ abiertas M r A, ∃ s, M * t + r = p.1 * s + p.2) ∨
    (∃ m, 1 ≤ m ∧ m < M * t + r ∧ Identicos (M * t + r) m)
  | .abierta, M, r, _, t => Or.inl ⟨(M, r), by simp [abiertas], t, rfl⟩
  | .regla pN pM m, M, r, h, t => Or.inr ⟨m.val t, reglaBien_bien h t⟩
  | .partir i d, M, r, h, t => by
    simp only [cubre, Bool.and_eq_true] at h
    obtain ⟨hi, hd⟩ := h
    have e : ∀ s, M * (2 * s) = 2 * M * s := fun s => by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    obtain ⟨s, hs⟩ : ∃ s, t = 2 * s ∨ t = 2 * s + 1 := ⟨t / 2, by omega⟩
    rcases hs with rfl | rfl
    · rw [e s]
      rcases cubre_bien i (2 * M) r hi s with ⟨p, hp, s', hs'⟩ | hm
      · exact Or.inl ⟨p, by simp only [abiertas, List.mem_append]; exact Or.inl hp, s', hs'⟩
      · exact Or.inr hm
    · have e2 : M * (2 * s + 1) + r = 2 * M * s + (r + M) := by
        rw [Nat.mul_add, Nat.mul_one, e s]
        omega
      rw [e2]
      rcases cubre_bien d (2 * M) (r + M) hd s with ⟨p, hp, s', hs'⟩ | hm
      · exact Or.inl ⟨p, by simp only [abiertas, List.mem_append]; exact Or.inr hp, s', hs'⟩
      · exact Or.inr hm
'''


POR_RAIZ = r'''
/-- De un árbol bien comprobado a la ley: fuera de las clases abiertas hay gemelo menor. -/
theorem por_raiz {r : Nat} {A : Arbol} (hc : cubre 36 r A = true)
    (hm : (abiertas 36 r A).all (fun q => q.1 == MF && decide (q.2 < MF)) = true)
    (N : Nat) (hr : N % 36 = r) (h : N % MF ∉ (abiertas 36 r A).map Prod.snd) :
    ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by
  have hN : N = 36 * (N / 36) + r := by omega
  rcases cubre_bien A 36 r hc (N / 36) with ⟨q, hq, s, hs⟩ | ⟨m, hm1, hm2, hm3⟩
  · exfalso
    apply h
    have hq' := List.all_eq_true.mp hm q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    obtain ⟨hq1, hq2⟩ := hq'
    rw [hq1, ← hN] at hs
    have hmod : N % MF = q.2 := by omega
    rw [hmod]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · rw [← hN] at hm2 hm3
    exact ⟨m, hm1, hm2, hm3⟩
'''


def generar(profundidad):
    MF = 36 * 2 ** (profundidad - 2)
    fuente = open(os.path.join(CARPETA, "IgualdadIdentitaria.lean"), encoding="utf-8").read()
    inicio = fuente.index("namespace IgualdadIdentitaria")
    fin = fuente.index("end IgualdadIdentitaria")
    cuenta = {"reglas": 0, "abiertas": 0}
    arboles = []
    for r in RAICES:
        arboles.append(arbol(36, r, 2, cuenta))
    rebeldes_final = 2 * MF // 12
    porcentaje = 100 * cuenta["abiertas"] / rebeldes_final
    print("profundidad", profundidad, "| módulo final", MF, "| reglas:", cuenta["reglas"],
          "| clases abiertas:", cuenta["abiertas"], "de", rebeldes_final, "rebeldes",
          "(" + str(round(porcentaje, 3)) + " %)", "| por arma:",
          {k: v for k, v in cuenta.items() if k not in ("reglas", "abiertas")})
    L = []
    L.append("/-")
    L.append("  Fase 2 «Ratón con Collatz» · 12-12-2026 · contraofensiva contra los rebeldes.")
    L.append("  ARCHIVO GENERADO por certificado.py (profundidad %d): no editar a mano." % profundidad)
    L.append("")
    L.append("  Rebeldes: los N que dejan resto 3 o 7 al dividir por 12, los únicos que")
    L.append("  IgualdadIdentitaria.lean dejó sin gemelo menor explícito. Este archivo copia el")
    L.append("  contenido de IgualdadIdentitaria.lean (para comprobarse suelto) y añade la campaña:")
    L.append("  %d reglas, cada una válida para una clase infinita de números." % cuenta["reglas"])
    L.append("  Resultado: la ley vale para todo N salvo %d restos módulo %d"
             % (cuenta["abiertas"], MF))
    L.append("  (%.3f %% de los rebeldes, %.4f %% de todos los enteros)."
             % (porcentaje, 100 * cuenta["abiertas"] / MF))
    L.append("  Solo Lean 4 base: se comprueba con `lean Contraofensiva.lean`.")
    L.append("-/")
    L.append("")
    L.append(fuente[inicio:fin].rstrip())
    L.append(MAQUINARIA.rstrip())
    L.append("")
    L.append("/-! ## El certificado: un árbol por cada rebelde módulo 36 -/")
    L.append("")
    L.append("/-- Módulo del nivel final. -/")
    L.append("abbrev MF : Nat := %d" % MF)
    for r, A in zip(RAICES, arboles):
        lineas = []
        escribir(A, lineas, "")
        L.append("")
        L.append("def arbol%d : Arbol :=" % r)
        L.extend(lineas)
        L.append("")
        L.append("theorem cubre%d : cubre 36 %d arbol%d = true := by decide +kernel" % (r, r, r))
        L.append("")
        L.append("theorem modulos%d :" % r)
        L.append("    (abiertas 36 %d arbol%d).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=" % (r, r))
        L.append("  by decide +kernel")
        L.append("")
        L.append("def abiertas%d : List Nat := (abiertas 36 %d arbol%d).map Prod.snd" % (r, r, r))
    L.append(POR_RAIZ.replace("MF", str(MF)).rstrip())    # omega necesita el número
    L.append("")
    L.append("/-! ## El resultado -/")
    L.append("")
    L.append("/-- Los restos módulo `MF` que la campaña deja abiertos. -/")
    L.append("def listaAbiertas : List Nat :=")
    L.append("  " + " ++ ".join("abiertas%d" % r for r in RAICES))
    L.append("")
    L.append("theorem cuantas_abiertas : listaAbiertas.length = %d := by decide +kernel" % cuenta["abiertas"])
    L.append("")
    L.append("/-- Todas las clases abiertas son rebeldes (resto 3 o 7 al dividir por 12). -/")
    L.append("theorem abiertas_son_rebeldes :")
    L.append("    listaAbiertas.all (fun x => x % 12 == 3 || x % 12 == 7) = true := by decide +kernel")
    L.append("")
    L.append("/-- La ley de Omar vale para todo N ≥ 2 cuyo resto módulo `MF` no está en la lista. -/")
    L.append("theorem ley_salvo_abiertas (N : Nat) (h2 : 2 ≤ N) (h : N % MF ∉ listaAbiertas) :")
    L.append("    ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by")
    L.append("  by_cases h37 : N % 12 = 3 ∨ N % 12 = 7")
    L.append("  · have raiz : N % 36 = 3 ∨ N % 36 = 7 ∨ N % 36 = 15 ∨ N % 36 = 19 ∨")
    L.append("        N % 36 = 27 ∨ N % 36 = 31 := by omega")
    L.append("    rcases raiz with hr | hr | hr | hr | hr | hr")
    n = len(RAICES)
    for k, r in enumerate(RAICES):
        # posición k dentro de ((((L0 ++ L1) ++ L2) ++ L3) ++ L4) ++ L5
        termino = "hm"
        if k > 0:
            termino = "List.mem_append.mpr (Or.inr hm)"
            izquierdas = n - 1 - k
        else:
            izquierdas = n - 1
        for i in range(izquierdas):
            termino = "List.mem_append.mpr (Or.inl (%s))" % termino
        L.append("    · exact por_raiz cubre%d modulos%d N hr (fun hm => h (%s))" % (r, r, termino))
    L.append("  · exact ley_fuera_de_3_y_7 N h2 (fun e => h37 (Or.inl e)) (fun e => h37 (Or.inr e))")
    L.append("")
    L.append("/-- Lo que falta, dicho exacto: Collatz equivale a la ley solo en las clases abiertas. -/")
    L.append("theorem collatz_iff_ley_en_abiertas :")
    L.append("    Collatz ↔ ∀ N, 2 ≤ N → N % MF ∈ listaAbiertas →")
    L.append("      ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by")
    L.append("  rw [← ley_iff_collatz]")
    L.append("  constructor")
    L.append("  · intro h N hN _")
    L.append("    exact h N hN")
    L.append("  · intro h N hN")
    L.append("    by_cases hab : N % MF ∈ listaAbiertas")
    L.append("    · exact h N hN hab")
    L.append("    · exact ley_salvo_abiertas N hN hab")
    L.append("")
    L.append("end IgualdadIdentitaria")
    L.append("")
    for nombre in ["cubre_bien", "ley_salvo_abiertas", "collatz_iff_ley_en_abiertas"]:
        L.append("#print axioms IgualdadIdentitaria.%s" % nombre)
    destino = os.path.join(CARPETA, "Contraofensiva.lean")
    with open(destino, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(L) + "\n")
    print("escrito", destino, "|", len(L), "líneas")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        PROFUNDIDAD = int(sys.argv[1])
    c.MAX_DOBLES = MAX_DOBLES
    sys.setrecursionlimit(10000)
    generar(PROFUNDIDAD)
