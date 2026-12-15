/- El insumo es la tabla externa de 30. Dos pasos de continuación
   sólo propagan las visitas que ya estaban presentes. -/
import CocienteVivas
namespace RamaImpar.Fraccion
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def clases30 (k : Nat) :=
  6391375*vivas 30 19 k +
  13715340*vivas 30 20 k +
  12172330*vivas 30 21 k +
  7273425*vivas 30 22 k +
  3382900*vivas 30 23 k +
  1256605*vivas 30 24 k +
  371105*vivas 30 25 k +
  85485*vivas 30 26 k +
  14830*vivas 30 27 k +
  1820*vivas 30 28 k +
  140*vivas 30 29 k +
  5*vivas 30 30 k

def viejas30 (k : Nat) :=
  1115609*vivas 30 19 k +
  2030753*vivas 30 20 k +
  1246932*vivas 30 21 k +
  426213*vivas 30 22 k +
  121430*vivas 30 23 k +
  35555*vivas 30 24 k +
  10905*vivas 30 25 k +
  2805*vivas 30 26 k +
  495*vivas 30 27 k +
  45*vivas 30 28 k

def unidas30 (k : Nat) :=
  4422092*vivas 30 19 k +
  3517966*vivas 30 20 k +
  1484028*vivas 30 21 k +
  476868*vivas 30 22 k +
  135990*vivas 30 23 k +
  38085*vivas 30 24 k +
  11480*vivas 30 25 k +
  3080*vivas 30 26 k +
  595*vivas 30 27 k +
  70*vivas 30 28 k

def clases31 (k : Nat) :=
  20106715*vivas 31 20 k +
  25887670*vivas 31 21 k +
  19445755*vivas 31 22 k +
  10656325*vivas 31 23 k +
  4639505*vivas 31 24 k +
  1627710*vivas 31 25 k +
  456590*vivas 31 26 k +
  100315*vivas 31 27 k +
  16650*vivas 31 28 k +
  1960*vivas 31 29 k +
  145*vivas 31 30 k +
  5*vivas 31 31 k

def viejas31 (k : Nat) :=
  3146362*vivas 31 20 k +
  3277685*vivas 31 21 k +
  1673145*vivas 31 22 k +
  547643*vivas 31 23 k +
  156985*vivas 31 24 k +
  46460*vivas 31 25 k +
  13710*vivas 31 26 k +
  3300*vivas 31 27 k +
  540*vivas 31 28 k +
  45*vivas 31 29 k

def unidas31 (k : Nat) :=
  7940058*vivas 31 20 k +
  5001994*vivas 31 21 k +
  1960896*vivas 31 22 k +
  612858*vivas 31 23 k +
  174075*vivas 31 24 k +
  49565*vivas 31 25 k +
  14560*vivas 31 26 k +
  3675*vivas 31 27 k +
  665*vivas 31 28 k +
  70*vivas 31 29 k

def clases32 (k : Nat) :=
  45994385*vivas 32 21 k +
  45333425*vivas 32 22 k +
  30102080*vivas 32 23 k +
  15295830*vivas 32 24 k +
  6267215*vivas 32 25 k +
  2084300*vivas 32 26 k +
  556905*vivas 32 27 k +
  116965*vivas 32 28 k +
  18610*vivas 32 29 k +
  2105*vivas 32 30 k +
  150*vivas 32 31 k +
  5*vivas 32 32 k

def viejas32 (k : Nat) :=
  6424047*vivas 32 21 k +
  4950830*vivas 32 22 k +
  2220788*vivas 32 23 k +
  704628*vivas 32 24 k +
  203445*vivas 32 25 k +
  60170*vivas 32 26 k +
  17010*vivas 32 27 k +
  3840*vivas 32 28 k +
  585*vivas 32 29 k +
  45*vivas 32 30 k

def unidas32 (k : Nat) :=
  12942052*vivas 32 21 k +
  6962890*vivas 32 22 k +
  2573754*vivas 32 23 k +
  786933*vivas 32 24 k +
  223640*vivas 32 25 k +
  64125*vivas 32 26 k +
  18235*vivas 32 27 k +
  4340*vivas 32 28 k +
  735*vivas 32 29 k +
  70*vivas 32 30 k

def Garantia (A B C : Nat) : Prop :=
  54*A ≤ 1000*B ∧ 676*A ≤ 10000*C ∧
  135*A + 10000*B ≤ 10000*C ∧ 5*B ≤ 4*C

theorem desde32 (k : Nat) : Garantia (clases32 k) (viejas32 k) (unidas32 k) := by
  have a := cociente (p:=171) (q:=100) (by decide +kernel) (by decide) 32
  have a21 : 21900*vivas 32 22 k ≤ 83790*vivas 32 21 k := a 21 k
  have a22 : 49000*vivas 32 23 k ≤ 130131*vivas 32 22 k := a 22 k
  have a23 : 76100*vivas 32 24 k ≤ 176472*vivas 32 23 k := a 23 k
  have a24 : 103200*vivas 32 25 k ≤ 222813*vivas 32 24 k := a 24 k
  have a25 : 130300*vivas 32 26 k ≤ 269154*vivas 32 25 k := a 25 k
  have a26 : 157400*vivas 32 27 k ≤ 315495*vivas 32 26 k := a 26 k
  have a27 : 184500*vivas 32 28 k ≤ 361836*vivas 32 27 k := a 27 k
  have a28 : 211600*vivas 32 29 k ≤ 408177*vivas 32 28 k := a 28 k
  have a29 : 238700*vivas 32 30 k ≤ 454518*vivas 32 29 k := a 29 k
  have a30 : 265800*vivas 32 31 k ≤ 500859*vivas 32 30 k := a 30 k
  have a31 : 292900*vivas 32 32 k ≤ 547200*vivas 32 31 k := a 31 k
  unfold Garantia clases32 viejas32 unidas32
  omega

theorem fuera {h w : Nat} (e : 3^w<2^h) (k : Nat) : vivas h w k=0 := by
  cases k <;> rw [vivas,if_neg (by omega)]

theorem pasa30 (k : Nat) :
    clases30 (k+1)=clases31 k ∧ viejas30 (k+1)=viejas31 k ∧
    unidas30 (k+1)=unidas31 k := by
  have g : vivas 31 19 k=0 := fuera (by decide) k
  unfold clases30 clases31 viejas30 viejas31 unidas30 unidas31
  simp +decide [vivas,g]
  omega

theorem pasa31 (k : Nat) :
    clases31 (k+1)=clases32 k ∧ viejas31 (k+1)=viejas32 k ∧
    unidas31 (k+1)=unidas32 k := by
  have g : vivas 32 20 k=0 := fuera (by decide) k
  unfold clases31 clases32 viejas31 viejas32 unidas31 unidas32
  simp +decide [vivas,g]
  omega

theorem desde30 (k : Nat) : Garantia (clases30 k) (viejas30 k) (unidas30 k) := by
  cases k with
  | zero => unfold Garantia; decide +kernel
  | succ k =>
    rw [(pasa30 k).1,(pasa30 k).2.1,(pasa30 k).2.2]
    cases k with
    | zero => unfold Garantia; decide +kernel
    | succ k =>
      rw [(pasa31 k).1,(pasa31 k).2.1,(pasa31 k).2.2]
      exact desde32 k

#print axioms desde32
#print axioms desde30
end RamaImpar.Fraccion
