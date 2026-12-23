import CodexBRecobraOrigen

/- Codex B · Obtener una V ya en el paso 14 de T. El prefijo
   del padre aporta todo el control de altura necesario. -/
namespace CodexBCorteCatorce
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBNudoDeV
open CodexBUltimoBrazo CodexBDosExcepciones CodexBFichaCorta CodexBTramosAltos
open CodexBAjusteEnlace CodexBPasoVeintiocho
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {r s x y w t : ℕ}

def marca (a : ℕ) :=
  if a=0 then 82 else if a=1 then 58 else if a=3 then 10 else if a=6 then 46 else 22

def Envia (r a : ℕ) := 10≤peso 14 r ∧ iterar 14 r%108=marca a
instance (r a : ℕ) : Decidable (Envia r a) := by unfold Envia;infer_instance

def tritos (r : ℕ) := peso 14 r-1

theorem sello (p : Padre s) : V s%108=marca (s%9) := by
  have h := (rasgo (CodexBPadresAltos.todas p)).2.1
  have := cuatro_padre p
  rw [V,marca];split_ifs <;> omega

theorem peso_final (g : Envia r w) : peso 16 r=peso 14 r+1 := by
  have h := g.2
  have e : iterar 14 r%4=2 := by rw [marca] at h;split_ifs at h <;> omega
  have a : iterar 14 r%2=0 := by omega
  have b : T (iterar 14 r)%2=1 := by rw [T,ite_eq_left a];omega
  have f : peso 2 (iterar 14 r)=1 := by rw [peso,a,peso,b,peso]
  rw [show 16=14+2 by decide,Cota.sumaPeso,f]

theorem oferta (p : Padre r) (q : Padre s) (g : Envia r (s%9)) :
    Oferta r s 14 (tritos r) 108 := by
  have v : peso 14 r=tritos r+1 := by have := g.1;rw [tritos];omega
  have e : 3^10≤3^(tritos r+1) :=
    Nat.pow_le_pow_right (by decide) (by rw [←v];exact g.1)
  refine ⟨by decide,by decide,v,by decide,by decide,?_,by omega,?_,g.2.trans (sello q).symm⟩
  · rw [pow_succ];ring
  have t := CodexBResiduoTrazo.tamano (J:=14) (r:=r) (b:=36)
    (CodexBTachaPadres.padres.2 _ p).2
  rw [v,pow_succ] at t
  omega

theorem reloj (g : Envia r w) (p : En r x) : peso 14 x=tritos r+1 := by
  rw [origen p,CodexBArranque.traslada _ (by decide : 14≤16),tritos]
  have := g.1;omega

theorem banda (g : Envia r w) (p : Cita r s 14 x y) : x<y ∧ 6*V x≤5*V y := by
  have h := CodexBDesfaseDiez.inferior 14 x
  rw [p.2.2,reloj g p.1,V] at h
  have c : 3^10*(x+1)≤2^14*(3*y+1+1) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by rw [tritos];have := g.1;omega : 10≤tritos r+1))).trans h
  rw [V,V];omega

theorem corto (g : Envia r w) (p : Cita r s 14 x y) : Corto (14+tritos r) x y := by
  obtain ⟨a,v⟩ := banda g p
  have b : tritos r≤13 := by have := CodexBTrazo.cota 14 r;rw [tritos];omega
  have j : 14+tritos r+1=14+peso 14 x := by rw [reloj g p.1];omega
  have u := mayor (CodexBPadresAltos.todas p.1.1) (CodexBTachaPadres.padres.2 _ p.1.1).1
    (x/589824)
  rw [←origen p.1] at u
  have t := CodexBDireccionPar.anterior x 13
  change camino (13+peso 14 x) x=2*iterar 14 x at t
  rw [p.2.2,show 13+peso 14 x=14+tritos r by omega] at t
  refine ⟨⟨a,by have := cuatro p.2.1;omega,⟨by rw [j,CodexBUveReal.atajo,p.2.2],?_⟩,t⟩,
    by omega,v,?_⟩
  · intro i l h
    rw [j] at h
    obtain ⟨o,e,f,w⟩ := clasica l h
    have := u.1 o e (by omega)
    omega
  intro i h
  have f : x≤V y := by rw [V];omega
  by_cases l : i=0
  · rw [l,camino];omega
  rw [j] at h
  obtain ⟨o,_,z,q⟩ := clasica (by omega) h
  have w : iterar o x≤2^14*V y :=
    (bruto _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) z) f)
  omega

theorem correcta (p : Padre r) (q : Padre s) (g : Envia r (s%9)) :
    Correcta r s (rapida r s 14 (tritos r)) := by
  have a : 2^14<3^tritos r := lt_of_lt_of_le (by decide : 2^14<3^9)
    (Nat.pow_le_pow_right (by decide) (by have := g.1;rw [tritos];omega))
  refine ⟨pareja p q (oferta p q g),show 0<14 by decide,a,fun u=>⟨u.1,u.2.1⟩,
    fun u=>corto g u,?_,?_⟩
  · intro x y v
    exact estricto (d:=14) (k:=tritos r) (by decide)
      (by have := cuatro v.1;omega) v.2.2 (reloj g v.1) a
  intro x y z w m n
  exact CodexBSaldoCorto.lineal m.2.2 n.2.2 (reloj g m.1)
    (CodexBSaldoCorto.mismo m.1 n.1 (by decide : 14≤16))

end CodexBCorteCatorce
#print axioms CodexBCorteCatorce.peso_final
#print axioms CodexBCorteCatorce.oferta
#print axioms CodexBCorteCatorce.corto
#print axioms CodexBCorteCatorce.correcta
