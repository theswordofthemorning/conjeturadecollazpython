import CodexBPrefijoCadena

/- Codex B · No se pueden canjear los impares de la cuota por
   más pares. Tabla de desigualdades para x ≥ 4096 y comprobación
   del pequeño tramo inicial. -/
namespace CodexBExcesoPar
open Salidas Reinicios CodexBSeparacionDePrecios CodexBCuotaCadena
open CodexBCotasCadena CodexBPrecioDeTres CodexBCuatroImpares CodexBTrazo
open CodexBDatosCadena CodexBFiltroInverso CodexBDosPares
variable {x y d j c : ℕ}

def delta (c : ℕ) : ℕ := 2+cuota c

def verifica (c w p d : ℕ) :=
  w+4≤p → p≤w+delta c → p≤d → d<2*p → 16-w+c<d-p →
  2^16*3^delta c<2^d*3^(w+delta c-p) ∧
  Brecha (2^16*3^delta c) 4096 (2^d*3^(w+delta c-p)) d p
instance (c w p d : ℕ) : Decidable (verifica c w p d) := by unfold verifica;infer_instance

set_option maxHeartbeats 15000000 in
theorem tabla : ∀ a : Fin 4, ∀ b : Fin 6, ∀ p : Fin 26, ∀ d : Fin 50,
    verifica (a.val+2) (b.val+11) p.val d.val := by decide +kernel

def casos (r : ℕ) : Bool :=
  if 4096≤r then true else
  (List.range 17).all fun i=>
    let c := coste r i
    if r=91 ∨ r=3007 then decide (c=2) else
    let w := peso i r+delta c
    decide (r ≤ iterar i r) && revisa r 1 (2*w) 0 w (iterar i r)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
theorem cortas : QuinceMenos.pendientes.all casos=true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem dos : [91,3007].all (fun r=>
    let p := peso 16 r+4
    (List.range (2*p)).all fun d=> decide (d≤22) ||
      acepta (fun y=>decide (r≤y)) d p (iterar 16 r))=true := by decide +kernel

attribute [local irreducible] T peso iterar QuinceMenos.pendientes

theorem larga (a : x%589824∈QuinceMenos.pendientes) (l : 4096≤x)
    (v : 2≤c ∧ c≤5) (g : iterar d y=iterar 16 x) (s : y<x)
    (p : peso d y≤peso 16 x+delta c) : pares d y≤pares 16 x+c := by
  have b := peso_padre a
  have t := cota 16 x
  have u := fecha a g s
  have e := corte a s g
  have f : delta c≤9 := by unfold delta cuota;split_ifs <;> decide
  by_contra! w
  unfold pares at w
  have z := tabla ⟨c-2,by omega⟩ ⟨peso 16 x-11,by omega⟩ ⟨peso d y,by omega⟩ ⟨d,by omega⟩
  simp only [Nat.sub_add_cancel v.1,Nat.sub_add_cancel b] at z
  obtain ⟨h,r⟩ := z e p (cota d y) u w
  exact h.not_ge (orden r (adelanto g s p) l)

theorem especial (a : x%589824∈QuinceMenos.pendientes) (v : x=91 ∨ x=3007)
    (g : iterar d y=iterar 16 x) (s : y<x) (p : peso d y≤peso 16 x+delta 2) :
    pares d y≤pares 16 x+2 := by
  change peso d y≤peso 16 x+4 at p
  have t := corte a s g
  have f := cota 16 x
  have u := fecha a g s
  have b : x∈[91,3007] := by simpa using v
  have h := List.all_eq_true.mp dos x b
  have e := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with w|w
  · unfold pares;omega
  exact (s.not_ge (of_decide_eq_true (correcta w ⟨g,by omega⟩))).elim

theorem no_sobra (a : x%589824∈QuinceMenos.pendientes) (l : j≤16)
    (e : c=coste (x%589824) j) (g : iterar d y=iterar j x) (s : y<x)
    (p : peso d y≤peso j x+delta c) : pares d y≤pares j x+c := by
  obtain ⟨i,h⟩ := Nat.exists_eq_add_of_le l
  have r : iterar (d+i) y=iterar 16 x := by rw [h,sumar d,sumar j,g]
  have v : peso (d+i) y≤peso 16 x+delta c := by
    rw [h,Cota.sumaPeso d,Cota.sumaPeso j,g];omega
  have fin : pares (d+i) y≤pares 16 x+c → pares d y≤pares j x+c := by
    have t := cota i (iterar j x)
    unfold pares
    rw [h,Cota.sumaPeso d,Cota.sumaPeso j,g]
    omega
  by_cases b : 4096≤x
  · exact fin (larga a b (by rw [e];exact CodexBAlzaCadena.rango _ _) r s v)
  have m := List.all_eq_true.mp cortas _ a
  rw [Nat.mod_eq_of_lt (by omega : x<589824)] at e m
  rw [casos,ite_eq_right b] at m
  have n := List.all_eq_true.mp m j (List.mem_range.mpr (by omega))
  simp only [←e] at n
  by_cases u : x=91 ∨ x=3007
  · rw [ite_eq_left u,decide_eq_true_eq] at n
    rw [n] at fin v ⊢
    exact fin (especial a u r s v)
  rw [ite_eq_right u,Bool.and_eq_true,decide_eq_true_eq] at n
  have q := (exacto (a:=1) (w:=peso j x+delta c) ⟨n.1,(by positivity : 0<3^(peso j x+delta c))⟩).mp n.2
  exact (s.not_ge (q d y g p).1).elim

end CodexBExcesoPar
#print axioms CodexBExcesoPar.no_sobra
#print axioms CodexBExcesoPar.tabla
#print axioms CodexBExcesoPar.cortas
#print axioms CodexBExcesoPar.dos
#print axioms CodexBExcesoPar.larga
#print axioms CodexBExcesoPar.especial
