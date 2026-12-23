import CodexBParEquilibrado

/- Codex B · Se levantan ambas ramas en paralelo. Con fechas iguales
   se desplazan los orígenes la misma cantidad y se conserva el
   primer encuentro en la V que corresponde a cada parámetro. -/
namespace CodexBTrasladaPar
open Salidas Reinicios CodexBResiduoTrazo CodexBRelojMixto CodexBTrazo
open CodexBVPrescrita CodexBVertice CodexBPrimeraV CodexBParEquilibrado
variable {d e w x y J K v r s H t : ℕ}

def sube (K w v t : ℕ) := v+2*3^(w+1+K)*t
def corre (K d w x t : ℕ) := x+2^(rama d w)*3^K*t

theorem vertice (p : EsV v) (g : Abierta v) (K w t : ℕ) (h : 0<w+K) :
    EsV (sube K w v t) ∧ Abierta (sube K w v t) ∧
    impar (sube K w v t)=impar v+2*3^(w+K)*t := by
  unfold EsV Abierta impar sube at *
  have u : 2*3^(w+1+K)*t=6*(3^(w+K)*t) := by ring
  rw [u]
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w+K≠0)
  rw [e,pow_succ',mul_assoc 2 (3*3^j),mul_assoc 3]
  omega

theorem mueve (p : EsV v) (g : Abierta v) (f : Rutas v d e w x y) (K t : ℕ) (o : 0<w+K) :
    Rutas (sube K w v t) d e w (corre K d w x t) (corre K e w y t) := by
  have u := (vertice (v:=v) p g K w t o).2.2
  obtain ⟨⟨a,b⟩,⟨c,l⟩⟩ := f
  have q : corre K d w x t=x+2^d*(2^(w+5)*3^K*t) := by unfold corre rama;ring
  have z : corre K e w y t=y+2^(e+1)*(2^(w+4)*3^K*t) := by unfold corre rama;ring
  unfold Rutas Trazo
  rw [q,z,u]
  rw [(alzar _ _ _).1,(alzar _ _ _).2,(alzar (e+1) _ _).1,(alzar (e+1) _ _).2,a,b,c,l]
  unfold sube
  exact ⟨⟨by ring,rfl⟩,by ring,rfl⟩

theorem mismos (l : J≤d) (p : Desde J K r x) (w t : ℕ) :
    Desde J K r (corre K d w x t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : corre K (J+i) w x t=x+modulo J K*(2^(i+w+5)*t) := by
    unfold corre modulo rama
    ring
  rw [e]
  exact ⟨by have := p.1;omega,by rw [Nat.add_mul_mod_self_left,p.2]⟩

theorem progresiones (h : EsV v) (g : Abierta v)
    (f : ∀ a≥H, Universal J K a w)
    (p : H+4≤d) (q : H+4≤e) (u : J≤H) (o : 0<w+K)
    (l : r<modulo J K) (k : s<modulo J K) :
    ∃ x y, ∀ t, let X:=corre K d w x t; let Y:=corre K e w y t
      Desde J K r X ∧ Desde J K s Y ∧ Encuentro (sube K w v t) d e w X Y := by
  obtain ⟨x,y,a,b,z⟩ := elige h g f p q l k
  refine ⟨x,y,fun t=>?_⟩
  obtain ⟨c,i,_⟩ := vertice h g K w t o
  exact ⟨mismos (u.trans (by omega : H≤d)) a _ _,
    mismos (u.trans (by omega : H≤e)) b _ _,juntos c i (mueve h g z K t o)⟩

end CodexBTrasladaPar

#print axioms CodexBTrasladaPar.vertice
#print axioms CodexBTrasladaPar.mueve
#print axioms CodexBTrasladaPar.progresiones

