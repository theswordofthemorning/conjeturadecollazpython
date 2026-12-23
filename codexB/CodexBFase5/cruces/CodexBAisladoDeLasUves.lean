import CodexBCuarentaYTres
import CodexBCopiasEnProgresion

/- Codex B · Dos tritos elegidos evitan todas las entradas. Doce
   divisiones después de la fecha 16 impiden ambas salidas. -/
namespace CodexBAisladoDeLasUves
open Salidas (iterar sumar T)
open CodexBRedDeOmar (Misma Minima)
open CodexBTextoDeUves (enlace Pieza)
open CodexBPrevioDeV (previo resto)
open CodexBRestosDeEntrada (catorce veintiocho)
open CodexBUltimoBrazo (V)
open CodexBRutaAbierta (vacia primera)
open CodexBCincoPuertas (cinco puerta)
open CodexBNudoDeV (En)
open CodexBArranque (Padre P)
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
variable {x r y t h k : ℕ}

def aislado (x : ℕ) := ∀ y, Misma x y → x=y
def despejado (k x : ℕ) :=
  (catorce ++ veintiocho).all (fun a=>a%k != V x%k)

theorem modulo16 : QuinceMenos.pendientes.all (fun r=>r%16 != 3)=true := by decide +kernel

attribute [local irreducible] T iterar catorce veintiocho QuinceMenos.pendientes
theorem sin_entrada (e : despejado k x=true) (l : k∣6561)
    (h : V x ≡ V y [MOD k]) : ¬previo y := by
  have a {m : ℕ} (p : k∣m) (g : V y%m∈catorce ++ veintiocho) : False := by
    have u := List.all_eq_true.mp e _ g
    rw [bne_iff_ne,Nat.mod_mod_of_dvd _ p] at u
    exact u h.symm
  intro b
  rcases resto b with g|g
  · exact a (l.trans (by decide : 6561∣19683)) (List.mem_append_left _ g)
  exact a l (List.mem_append_right _ g)

theorem sin_salida (h : iterar 16 x%4096=0) {d : Pieza} (e : enlace d x y) : False := by
  cases d with
  | una r s =>
    rw [enlace] at e
    have u := List.all_eq_true.mp modulo16 _ e.2.1.1
    rw [bne_iff_ne,←e.2.1.2] at u
    have l := CodexBNudoDeV.cuatro e.2.1
    rw [show 16=14+2 by decide,sumar,e.2.2,V] at h
    simp only [iterar,T] at h
    split_ifs at h <;> omega
  | dos r s =>
    rw [enlace] at e
    obtain ⟨j,f⟩ := e.2.2.1
    rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cinco e.2.1.1).1,puerta] at h
    split_ifs at h

theorem solo (e : despejado 243 x=true) (h : iterar 16 x%4096=0) : aislado x := by
  rintro y ⟨v,_,_,a,b⟩
  rcases primera a with ⟨rfl,_⟩|⟨_,_,_,_,g,_⟩
  · exact (vacia b (sin_entrada e (by decide) (Nat.ModEq.refl _))).1.symm
  exact (sin_salida h g).elim

theorem minimo (p : aislado x) : Minima x := fun y g=>(p y g).le

theorem traslada (e : despejado 243 x=true) (h : x ≡ y [MOD 81]) : despejado 243 y=true := by
  have t : V x%243=V y%243 := (Nat.ModEq.mul_left' 3 h).add_right 1
  rwa [despejado,←t]

theorem marca : (List.range 81).all (fun a=>
    !(a%9 ∈ ([0,1,3,6,7] : List ℕ)) ||
    (List.range 9).any (fun t=>despejado 243 (P a t)))=true := by
  decide +kernel

theorem elige (p : Padre r) : ∃ t<9, despejado 243 (P r t)=true := by
  have u := List.all_eq_true.mp marca (r%81) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have c : r%81%9∈([0,1,3,6,7] : List ℕ) := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 9∣81)]
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (CodexBArranque.rasgo (CodexBPadresAltos.todas p)).2.1
  simp only [c,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true,List.mem_range] at u
  obtain ⟨t,l,e⟩ := u
  exact ⟨t,l,traslada e ((Nat.mod_modEq _ _).add_right _)⟩

end CodexBAisladoDeLasUves
#print axioms CodexBAisladoDeLasUves.sin_entrada
#print axioms CodexBAisladoDeLasUves.sin_salida
#print axioms CodexBAisladoDeLasUves.solo
#print axioms CodexBAisladoDeLasUves.elige
