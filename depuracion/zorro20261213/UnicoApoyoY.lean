/- La pareja de antecedentes derechos fuerza un índice elegido
   inferior. Por ello no se presenta en los apoyos perdidos. -/
import AntecedentesY
namespace UnicoApoyoY
open AntecedentesY FibraRegreso InduccionImpares ApoyoOmitido
open TechoFuente BiyeccionRetorno

variable {j k l m e v w H h : Nat}

theorem pareja (g : Valor j e v) :
    (∃ k l, k<l ∧ Anterior j k ∧ Anterior j l) ↔ (2^e*v)%27=7 := by
  constructor
  · rintro ⟨a,b,x,u,t⟩
    have := (dos u t x).2 e v g
    omega
  intro o
  let a := 2^e*v/27
  have q : 27*a+7=2^e*v := by unfold a;omega
  refine ⟨a,48*a+12,by omega,suficiente g ?_,suficiente g ?_⟩
  · exact Or.inl (by omega)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

theorem derecho (g : Valor m e v) : Valor (9*m+2) (e+2) v := by
  refine ⟨?_,g.2⟩
  rw [Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
  have := g.1
  omega

theorem anterior (g : Valor m e v) (r : 27*k+7=2^(e+2)*v) :
    k<m ∧ k%4=3 ∧ BiyeccionRetorno.Par (9*k+2) (3*m) := by
  have t : Anterior (9*m+2) k := suficiente (derecho g) (Or.inl (by omega))
  have z := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) e)
  rw [Nat.pow_add,Nat.mul_comm (2^e),Nat.mul_assoc] at r
  have := g.1
  exact ⟨by omega,by omega,BiyeccionRetorno.derecha.mp ⟨by omega,t⟩⟩

theorem excluye (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H) (g : Valor m e v) :
    (2^(e+2)*v)%27≠7 := by
  intro f
  obtain ⟨k,l,i,u,o⟩ := (pareja (derecho g)).mpr f
  obtain ⟨s,_,p⟩ := anterior g ((dos u o i).2 _ _ (derecho g))
  have z := AntecedenteOmitido.orden a b p
  have := a.2.1
  unfold codigo at z
  split at z <;> omega

theorem unico (a : Perdido w m (2^(h+1)) H) (b : maximo h≤H)
    (u : Anterior (9*m+2) k) (o : Anterior (9*m+2) l) : k=l := by
  obtain ⟨e,v,g,_⟩ := CuentaRegreso.todos m
  have z := excluye a b g
  rcases Nat.lt_trichotomy k l with x|x|x
  · exact False.elim (z ((pareja (derecho g)).mp ⟨k,l,x,u,o⟩))
  · exact x
  exact False.elim (z ((pareja (derecho g)).mp ⟨l,k,x,o,u⟩))

#print axioms pareja
#print axioms anterior
#print axioms excluye
#print axioms unico
end UnicoApoyoY
