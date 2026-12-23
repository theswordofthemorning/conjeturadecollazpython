import CodexBTablaDeRodeos
import CodexBPresupuestoDeRodeo

/- Codex B · Para toda unidad ternaria, hay un camino inverso
   sin cortes que deja una vuelta completa de duplicaciones libres
   a dieciocho tritos. Se necesitan a lo sumo dos pasos impares. -/
namespace CodexBRodeoDeLosCortes
open Salidas (iterar T)
open CodexBPresupuestoDeRodeo (Via quieto uno)
open CodexBClasesCriticas (pertenece)
open CodexBVerificaRodeo (Fila posicion_fila posicion_salida rodeo espacio lee fila)
open CodexBTablaDeRodeos (tabla correcta)
open CodexBVentanaPorCortes (visto)
open CodexBPasoTernario (unidad)
attribute [local irreducible] T iterar tabla CodexBClasesCriticas.clases
variable {x y z i d n k b : ℕ} {f : Fila}

def libre (z n : ℕ) := ∀ i, 0 < i → i≤n → ¬pertenece (2^i*z)

theorem usa (h : x%3≠0) (e : ¬pertenece x) : visto 44 x := by
  obtain ⟨w,p,j,l,v⟩ := not_not.mp (mt (CodexBCortesCriticos.entre_fechas h).mp e)
  exact ⟨w,p,16+j,by omega,v⟩

theorem dobla (p : z%3≠0) (u : libre z n) (t : d≤n) : Via (2^d*z) z d 0 := by
  induction d with
  | zero => rw [pow_zero,one_mul];exact quieto _ _ _
  | succ d ih =>
    have r := uno (usa (unidad _ p (d+1)) (u _ (by omega) t))
      (show (2^(d+1)*z)%2≤0 by rw [pow_succ',mul_assoc];omega)
    have e : T (2^(d+1)*z)=2^d*z := by rw [pow_succ',mul_assoc,T,ite_eq_left (by omega)];omega
    rw [e] at r
    exact (r.une (ih (by omega))).amplia (by omega) le_rfl

theorem desvio (l : 0<x) (e : 2^k*(2*x) ≡ f.r [MOD 3^f.h]) (p : f∈tabla)
    (v : rodeo tabla f k b n=true) :
    ∃ y, y%3≠0 ∧ x≤2*y ∧ Via y x 1 1 ∧ y ≡ 2^b [MOD 3^(f.h-1)] ∧ libre y n := by
  have t := (posicion_fila (fila correcta p).1).1
  have g : 2*x ≡ 3*2^b+1 [MOD 3^f.h] :=
    Nat.ModEq.cancel_left_of_coprime (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _)
      (e.trans (posicion_salida v).symm)
  rw [show f.h=f.h-1+1 by omega,pow_succ'] at g
  have u : (2*x)%3=(3*2^b+1)%3 := g.of_dvd (dvd_mul_right 3 _)
  let y := 2*x/3
  have c : 2*x=3*y+1 := by unfold y;omega
  rw [c] at g
  have m := Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0) (g.add_right_cancel' 1)
  have j : y%3≠0 := by
    have a : y%3=2^b%3 := m.of_dvd (dvd_pow_self 3 (by omega))
    have r := unidad 1 (by decide) b
    rwa [a,←mul_one (2^b)]
  have m0 : ¬pertenece y := by
    simpa only [pow_zero,one_mul] using espacio correcta p v m (Nat.zero_le n)
  refine ⟨y,j,by omega,?_,m,fun i _ a=>espacio correcta p v m a⟩
  have r := uno (usa j m0) (show y%2≤1 by omega)
  rwa [show T y=x by rw [T,ite_eq_right (by omega)];omega] at r

theorem obstaculo (a : ¬libre z n) :
    ∃ d, 0<d ∧ d≤n ∧ libre z (d-1) ∧ pertenece (2^d*z) := by
  classical
  unfold libre at a
  push Not at a
  obtain ⟨r,l,u⟩ := Nat.find_spec a
  refine ⟨Nat.find a,r,l,fun i t b e=>?_,u⟩
  exact (Nat.find_min a (by omega : i < Nat.find a)) ⟨t,by omega,e⟩

theorem evita (q : z%3≠0) (s : libre z (d-1))
    (e : 2^d*z ≡ f.r [MOD 3^f.h]) (p : f∈tabla)
    (t : k<d) (v : rodeo tabla f k b n=true) :
    ∃ y, y%3≠0 ∧ z≤2*y ∧ Via y z d 1 ∧ y ≡ 2^b [MOD 3^(f.h-1)] ∧ libre y n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le t
  have h : 2^k*(2*(2^i*z)) ≡ f.r [MOD 3^f.h] := by
    rwa [pow_add,pow_succ,mul_assoc,mul_assoc] at e
  have l : 0<2^i*z := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨y,j,c,g,m,b⟩ := desvio l h p v
  exact ⟨y,j,(Nat.le_mul_of_pos_left _ (by positivity)).trans c,
    (g.une (dobla q s (by omega))).amplia (by omega) le_rfl,m,b⟩

theorem prepara (p : z%3≠0) (m : n≤7874256) :
    ∃ y, y%3≠0 ∧ z≤2*y ∧ Via y z n 1 ∧ libre y n := by
  by_cases u : libre z n
  · exact ⟨z,p,by omega,quieto _ _ _,u⟩
  obtain ⟨d,l,r,a,g⟩ := obstaculo u
  obtain ⟨f,t,e⟩ := lee correcta g
  obtain ⟨y,j,c,q,_,b⟩ := evita p a e t l (fila correcta t).2.2.1
  exact ⟨y,j,c,q.amplia r le_rfl,fun i h k=>b i h (k.trans m)⟩

theorem vuelta (p : z%3≠0) :
    ∃ y, y%3≠0 ∧ z≤4*y ∧ Via y z 258280592 2 ∧ libre y 258280326 := by
  obtain ⟨w,h,l,a,s⟩ := prepara p (n:=266) (by decide)
  by_cases u : libre w 258280326
  · exact ⟨w,h,by omega,a.amplia (by decide) (by decide),u⟩
  obtain ⟨d,o,lim,b,g⟩ := obstaculo u
  have r : 266<d := lt_of_not_ge (fun f=>s d o f g)
  obtain ⟨f,t,e⟩ := lee correcta g
  obtain ⟨_,k,_,j⟩ := fila correcta t
  obtain ⟨v,c,m,x,_,q⟩ := evita h b e t (k.trans_lt r) j
  exact ⟨v,c,by omega,(x.une a).amplia (by omega) le_rfl,q⟩

end CodexBRodeoDeLosCortes
#print axioms CodexBRodeoDeLosCortes.dobla
#print axioms CodexBRodeoDeLosCortes.desvio
#print axioms CodexBRodeoDeLosCortes.evita
#print axioms CodexBRodeoDeLosCortes.vuelta
