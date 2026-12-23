import CodexBTamanoSocio

/- Codex B · Para todo x fijo hay filas de consecutivos que lo
   encuentran en su propia fecha. Cada fila tiene peso común.
   Se puede prescribir el resto de la primera entrada. -/
namespace CodexBBloqueFijo
open Salidas Reinicios CodexBSincronia CodexBTodoBloque CodexBTamanoSocio
open CodexBResiduoTrazo CodexBTrazo IgualdadIdentitaria CodexBIdentidad
variable {x y L J K r : ℕ}

theorem cita (J K L : ℕ) : ∃ w H, ∀ d≥H, ∀ r<modulo J K, ∀ y, y%3≠0 →
    ∃ z, 0<z ∧ z%modulo J K=r ∧ 2^(d-2*w)*y≤z ∧
      ∀ i≤L, Trazo d w (z+i) y ∧ camino (d+w) (z+i)=y := by
  obtain ⟨D,_,u⟩ := simultaneo J L
  let w := D+1+0
  refine ⟨w,max (2*w) (D+2*3^(K+D)+4*0),fun d t r l y v=>?_⟩
  obtain ⟨z,p,b,c⟩ := u K 0 d (by omega) r l y v
  have g : Trazo d w z y := c 0 (by omega)
  exact ⟨z,p,b,amplifica g (by omega),fun i j=>⟨c i j,(limites (c i j)).2.2⟩⟩

theorem fase (p : 0<x) (J K L : ℕ) :
    ∃ w H, ∀ d≥H, ∀ r<modulo J K, ∃ z, 0<z ∧ z%modulo J K=r ∧
      2^(d-2*w)≤z ∧ ∀ i≤L, Trazo d w (z+i) (iterar d x) := by
  obtain ⟨w,H,f⟩ := cita J K L
  refine ⟨w,max H x,fun d t r l=>?_⟩
  have q : iterar d x%3≠0 := by
    intro h
    have := Nat.le_of_dvd p ((CodexBFaseTrece.tres _ _).mp h)
    have := Nat.lt_two_pow_self (n:=d)
    omega
  obtain ⟨z,b,s,g,u⟩ := f d (by omega) r l _ q
  exact ⟨z,b,s,(Nat.le_mul_of_pos_right _ (show 0< iterar d x by omega)).trans g,
    fun i h=>(u i h).1⟩

theorem bloque (p : 0<x) (a : r<modulo J K) (L B : ℕ) :
    ∃ z>B, z%modulo J K=r ∧ ∀ i≤L, Coinciden x (z+i) := by
  obtain ⟨w,H,f⟩ := fase p J K L
  let d := max H (2*w+B)
  obtain ⟨z,_,s,l,u⟩ := f d (le_max_left _ _) r a
  have g : B≤d-2*w := by unfold d;omega
  have := Nat.lt_two_pow_self (n:=d-2*w)
  exact ⟨z,by omega,s,fun i h=>⟨d,(u i h).1.symm⟩⟩

theorem clase (p : 0<x) (a : r<modulo J K) (L B : ℕ) :
    ∃ z>B, z%modulo J K=r ∧ ∀ i≤L, Identicos x (z+i) := by
  obtain ⟨z,t,k,u⟩ := bloque p a L B
  exact ⟨z,t,k,fun i l=>CodexBHojaFija.claseDe (u i l)⟩

end CodexBBloqueFijo

#print axioms CodexBBloqueFijo.cita
#print axioms CodexBBloqueFijo.fase
#print axioms CodexBBloqueFijo.bloque
#print axioms CodexBBloqueFijo.clase

