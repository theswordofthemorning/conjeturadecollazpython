import CodexBSeisSalidas

/- Codex B · Para los seis emisores ordinarios, se alinean tanto
   las llegadas al propio candidato como las que compiten por la V
   siguiente. El 33279 y los otros tres cortos se tratan aparte. -/
namespace CodexBCopiaDeLaCorta
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBNudoCorto
open CodexBNudoDeV (En)
open CodexBCincoPuertas CodexBPrevioDeV CodexBDosExcepciones
open CodexBSeisSalidas CodexBCuatroDescartes CodexBMismasEntradas
open CodexBSelloDeEntrada (sello ajuste ajuste_puerta)
open CodexBCopiaDelCamino (Par)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u x y z v : ℕ}

theorem firma (p : Cita r s 14 x z) (e : iterar 2 x%4096=puerta s) :
    4*sello s z=32768+6561*(9*x+5) := by
  have j : iterar 2 x=puerta s+4096*(iterar 2 x/4096) := by rw [←e,Nat.mod_add_div]
  have g := CodexBDosLecturas.dos_pasos (CodexBNudoDeV.cuatro p.1)
  rw [V] at g
  have u := p.2.2
  rw [show 14=2+12 by decide,Salidas.sumar,j,(levanta (cinco p.2.1.1) _).1] at u
  have := ajuste_puerta s
  rw [sello];omega

theorem alinea (e : Alinea r t x y) (p : Cita r s 14 x z) (q : Cita t u 14 y v)
    (h : especial r) (g : especial t) : sello s z ≡ sello u v [MOD 3^26] := by
  obtain ⟨a,b⟩ := (dos p).mp h
  obtain ⟨c,d⟩ := (dos q).mp g
  have m : r%9=t%9 := by
    have l := e.1
    unfold CodexBCambiaTresSiete.Parecidas at l
    have := p.1.2;have := q.1.2;omega
  have l := e.2
  rw [sello,sello,show ajuste r=ajuste t by unfold ajuste;rw [m],V,V] at l
  have i := Nat.ModEq.cancel_left_of_coprime (by decide : (3^26).gcd 4096=1)
    (l.add_right_cancel' _)
  have o := (i.add_right_cancel' 1).mul_left 3
  rw [←mul_assoc,←mul_assoc,show (3:ℕ)*3=9 by decide] at o
  apply Nat.ModEq.cancel_left_of_coprime (by decide : (3^26).gcd 4=1)
  rw [firma p b,firma q d]
  exact ((o.add_right 5).mul_left 6561).add_left _

theorem pasa (p : En r x) (q : En t y) (e : Alinea r t x y)
    (g : Par x y 98) (l : especial r ↔ especial t) (b : ¬CodexBCortesPorPadre.corto r)
    (i : ¬previo x) : Comparte x → Comparte y := by
  rintro ⟨a,z,m,k,s,h,f⟩
  have u := f.1.2.symm.trans p.2
  subst k
  have r0 := (necesario h f i b).1
  have j := g.1.2.1
  rw [p.2,q.2] at j
  obtain ⟨v,c,_⟩ := CodexBTransportaCatorce.transfiere (b:=84) f q
    (j.mp (CodexBTransportaCatorce.emisor f)) g.2
  obtain ⟨w,d⟩ := lleva28 h c.2.1 (alinea e f c r0 (l.mp r0))
  exact ⟨w,v,m,t,_,d,c⟩

end CodexBCopiaDeLaCorta
#print axioms CodexBCopiaDeLaCorta.firma
#print axioms CodexBCopiaDeLaCorta.alinea
#print axioms CodexBCopiaDeLaCorta.pasa
