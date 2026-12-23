import CodexBReservaDeOnce

/- Codex B · Hacia el padre 639 y desde él. Hacia un padre de
   columna cero se elige un sufijo entre a lo sumo cuatro opciones
   por peso. Desde 639 se usa uno fijo por columna. -/
namespace CodexBPorSeiscientosTreintaYNueve
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedAmpliada (via)
open CodexBUltimoBrazo (V)
open CodexBDeCualquierPadreACualquiera (Cruce pasa)
open CodexBSetentaYDos (vale)
open CodexBCruceVeintisiete (por construye)
open CodexBOncePasosDeV (toma sirve peso_maximo)
open CodexBReservaDeOnce (libre once facil)
open CodexBAjusteEnlace (Enlace)
set_option maxRecDepth 52000
set_option maxHeartbeats 50000000
set_option Elab.async false
variable {x y r s p g q m i : ℕ}

def tramo (y x : ℕ) := Cruce y x ∧ libre x
def candidatos (p : ℕ) := match p with
  | 12 => [683]
  | 13 => [2]
  | 14 => [8,12]
  | 15 => [32,42,40]
  | _ => [128,170,212,227]

def k (g q : ℕ) := ((g+81-q%81)*74)%81
def bueno (p g i q : ℕ) := sirve p q (3*i+1) ∧ vale ((iterar 11 (q+2048*k g q)-1)/3)=true
instance (p g i q : ℕ) : Decidable (bueno p g i q) := by unfold bueno;infer_instance
def caso (p g : ℕ) := decide (p=16 ∧ g%3≠2) ||
    (candidatos p).any (fun q=>decide (bueno p g 0 q))

theorem completa : [12,13,14,15,16].all (fun p=>(List.range 81).all (caso p))=true := by
  decide +kernel

def hacia (i : ℕ) := toma i 2 1394 74 158 177
theorem regresa : [0,1,3,6,7].all (fun i=>
    decide (bueno (peso 16 639) (iterar 16 639%81) i (hacia i)))=true := by decide +kernel
theorem centro : Padre 639 := by unfold Padre;decide +kernel
theorem primero : sirve 11 303 1 := by decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxRecDepth 4800

theorem veintisiete (h : En r y) (e : iterar 16 y=q+2048*m) :
    m ≡ k (iterar 16 r%81) q [MOD 81] := by
  have a := CodexBRestosDeEntrada.prefijo h
  unfold k Nat.ModEq
  rw [e] at a
  omega

theorem libre_al_llegar (h : por r s q y x)
    (b : bueno (peso 16 r) (iterar 16 r%81) (s%9) q) : libre x := by
  obtain ⟨m,e⟩ := h.2.2.1
  have a := veintisiete h.1 e
  have w := b.1.2.1
  have t := CodexBTrazo.cota 16 r
  obtain ⟨d,u⟩ := pow_dvd_pow 3 (by omega : 2≤peso 11 q)
  have f : iterar 11 (q+2048*k (iterar 16 r%81) q) ≡ V x [MOD 729] := by
    rw [←h.2.2.2,show 27=16+11 by rfl,sumar,e,(alzar _ _ _).1,(alzar 11 q m).1,
      u,mul_comm (3^2),mul_assoc,mul_assoc d _ m]
    exact ((a.symm.mul_left' 9).mul_left d).add_left _
  apply facil (via h.2.1)
  have l := b.2
  unfold vale at l ⊢
  rw [V,Nat.ModEq] at f
  rw [show x%243=((iterar 11 (q+2048*k (iterar 16 r%81) q)-1)/3)%243 by omega]
  exact l

theorem usando (a : Padre r) (h : Padre s)
    (b : bueno (peso 16 r) (iterar 16 r%81) (s%9) q) : Enlace r s 27 17 tramo := by
  have f := b.1
  rw [←show V s%27=3*(s%9)+1 by unfold V;omega] at f
  obtain ⟨u,m,v,j,d⟩ := construye a h f
  exact ⟨u,m,v,j,fun n=>⟨pasa (d n) f,libre_al_llegar (d n) b⟩⟩

theorem entra (a : Padre r) (h : Padre s) (c : s%9=0) : Enlace r s 27 17 tramo := by
  obtain ⟨p,z⟩ := CodexBCincoPuertas.ancho (dentro a 0)
  by_cases f : peso 16 r=11
  · have g : sirve (peso 16 r) 303 (V s%27) := by
      rw [f,show V s%27=1 by unfold V;omega]
      exact primero
    obtain ⟨u,m,v,j,d⟩ := construye a h g
    exact ⟨u,m,v,j,fun n=>⟨pasa (d n) g,once (d n) f⟩⟩
  have b : peso 16 r∈([12,13,14,15,16] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have d := List.all_eq_true.mp completa _ b
  have t := List.all_eq_true.mp d (iterar 16 r%81) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have k : ¬(peso 16 r=16 ∧ iterar 16 r%81%3≠2) := by
    rintro ⟨e,u⟩;have := peso_maximo e;omega
  simp only [caso,decide_eq_false k,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at t
  obtain ⟨q,_,g⟩ := t
  exact usando a h (q:=q) (by rwa [c])

theorem sale (a : Padre s) : Enlace 639 s 27 17 tramo := by
  have c : s%9∈([0,1,3,6,7] : List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (CodexBArranque.rasgo (CodexBPadresAltos.todas a)).2.1
  exact usando centro a (of_decide_eq_true (List.all_eq_true.mp regresa _ c))

end CodexBPorSeiscientosTreintaYNueve
#print axioms CodexBPorSeiscientosTreintaYNueve.completa
#print axioms CodexBPorSeiscientosTreintaYNueve.entra
#print axioms CodexBPorSeiscientosTreintaYNueve.sale
